module

public import ChargeBoundary
public import PilotExtension

@[expose] public section

/-! Splitting an ordered momentum gap by a smeared insertion.
The momentum of the insertion is a difference of two adjacent momenta.
The external damping is allowed to move in an arbitrary continuous way.
One new heat factor tends to the boundary. -/
open MeasureTheory Set Filter Topology
open scoped Real
noncomputable section
namespace SpinGap.Pilot.ChargeBoundary
open Residual Boundary
variable {X Y H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {S : Set X} {T : Set Y} {A : Form X} {B : Form Y}

lemma product_interior (ha : A ∈ Residual.interior S) (hb : B ∈ Residual.interior T) :
    A.coprod B ∈ Residual.interior (S ×ˢ T) := by
  obtain ⟨c,hc,h⟩ := ha
  obtain ⟨d,hd,k⟩ := hb
  refine ⟨min c d,lt_min hc hd,fun z hz => ?_⟩
  rw [ContinuousLinearMap.coprod_apply,Complex.add_re,Prod.norm_def]
  have h₁ := h _ hz.1
  have h₂ := k _ hz.2
  rcases le_total ‖z.1‖ ‖z.2‖ with he|he
  · rw [max_eq_right he]
    linarith [mul_nonneg hc.le (norm_nonneg z.1),
      mul_le_mul_of_nonneg_right (min_le_right c d) (norm_nonneg z.2)]
  · rw [max_eq_left he]
    linarith [mul_nonneg hd.le (norm_nonneg z.2),
      mul_le_mul_of_nonneg_right (min_le_left c d) (norm_nonneg z.1)]

/-- The second component is an arbitrary linear shift of a freely chosen
sign of the inserted momentum. Invertibility holds even at an endpoint
of the word, where the neighboring momentum is zero. -/
def change (u : X →L[ℝ] Y) (b : Y ≃L[ℝ] Y) : (X × Y) ≃L[ℝ] X × Y :=
  (ContinuousLinearEquiv.refl ℝ X).skewProd b u

def transfer (u : X →L[ℝ] Y) (b : Y ≃L[ℝ] Y) : (X × Y) →L[ℝ] Y :=
  (ContinuousLinearMap.snd ℝ X Y).comp (change u b).toContinuousLinearMap

lemma transfer_apply (u : X →L[ℝ] Y) (b : Y ≃L[ℝ] Y) (p : X × Y) :
    transfer u b p = b p.2 + u p.1 := rfl

def test (u : X →L[ℝ] Y) (b : Y ≃L[ℝ] Y) (f : SchwartzMap X ℂ) (g : SchwartzMap Y ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (change u b) (Tests.tensor f g)

lemma test_apply (u : X →L[ℝ] Y) (b : Y ≃L[ℝ] Y)
    (f : SchwartzMap X ℂ) (g : SchwartzMap Y ℂ) (p : X × Y) :
    test u b f g p = f p.1 * g (transfer u b p) := rfl

lemma test_cont (u : X →L[ℝ] Y) (b : Y ≃L[ℝ] Y) (g : SchwartzMap Y ℂ) :
    Continuous (fun f : SchwartzMap X ℂ => test u b f g) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (change u b)).continuous.comp
    (Tests.tensor_cont.comp (continuous_id.prodMk continuous_const))

def wave (u : X →L[ℝ] Y) (b : Y ≃L[ℝ] Y) (K : H →L[ℝ] Form Y) :
    H →L[ℝ] Form (X × Y) :=
  ((ContinuousLinearMap.compL ℝ (X × Y) Y ℂ).flip (transfer u b)).comp K

lemma wave_apply (u : X →L[ℝ] Y) (b : Y ≃L[ℝ] Y) (K : H →L[ℝ] Form Y)
    (v : H) (p : X × Y) : wave u b K v p = K v (transfer u b p) := rfl

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
  [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
  {K : H →L[ℝ] Form Y}

/-- The limiting test in the full momentum space, after the change to
external momenta and the difference measured by the stress insertion. -/
theorem split_limit (μ : Measure H) [μ.IsAddHaarMeasure] (φ : SchwartzMap H ℂ)
    (u : X →L[ℝ] Y) (b : Y ≃L[ℝ] Y) {D : ℝ → Form X}
    (hd : Tendsto D (𝓝[>] 0) (𝓝 A)) (ha : A ∈ Residual.interior S)
    (hb : B ∈ Residual.interior T) (hi : ∀ v p, (K v p).re = 0)
    {g : SchwartzMap Y ℂ} (hg : ∀ p, (∫ v, φ v * Complex.exp (K v p) ∂μ) = g p)
    (W : SchwartzMap (X × Y) ℂ →L[ℂ] ℂ)
    (hs : Carriers.OnCompact (S ×ˢ T) W) (hc : IsClosed (S ×ˢ T)) :
    Tendsto (fun s : ℝ => ∫ v, φ v *
      W (packet (S ×ˢ T) ((D s).coprod (s • B) + wave u b K v)) ∂μ)
      (𝓝[>] 0) (𝓝 (W (test u b (packet S A) g))) := by
  let L := B.comp (ContinuousLinearMap.snd ℝ X Y)
  have hl : Nonpositive (S ×ˢ T) L := fun _ hp => nonpositive hb _ hp.2
  have hu : ∀ᶠ s in 𝓝[>] 0, D s ∈ Residual.interior S :=
    hd.eventually ((interior_open S).mem_nhds ha)
  have hfull : ∀ᶠ s in 𝓝[>] 0, (D s).coprod (s • B) ∈ Residual.interior (S ×ˢ T) := by
    filter_upwards [hu,self_mem_nhdsWithin] with s hu' hs'
    exact product_interior hu' (scale_interior hb hs')
  let f (s : ℝ) := test u b (packet S (D s)) g
  have hf : Tendsto f (𝓝[>] 0) (𝓝 (test u b (packet S A) g)) :=
    ((test_cont u b g).tendsto _).comp ((packet_cont ha).tendsto.comp hd)
  refine integrated μ φ hfull hl (K := wave u b K) (fun v p => hi v _) hf ?_ W hs hc
  filter_upwards [hu] with s hu'
  intro p hp
  have hnear := (continuous_fst.tendsto p).eventually (packet_near hu' hp.1)
  filter_upwards [hnear] with q hq
  change packet S (D s) q.1 = Complex.exp (D s q.1) at hq
  simp only [wave_apply,hg,ContinuousLinearMap.coprod_apply,Complex.exp_add,f,test_apply,hq]
  change _ = Complex.exp ((s • B) q.2) * _
  ring

end SpinGap.Pilot.ChargeBoundary
