module

public import ChargeLift
public import RealCharge

@[expose] public section

open scoped ContDiff

/-! The one-dimensional weak jump for a fixed real spatial test. This
matches the boundary convention in SpinGap.Charge.Slice. -/
open MeasureTheory Set Filter Topology Function
open scoped Real InnerProductSpace
noncomputable section
namespace SpinGap.Pilot.ChargeBoundary
open Profile Tube Wightman
variable {n : ℕ}

/-- Product Lebesgue measure, with the time coordinate first. -/
lemma coords_volume : MeasurePreserving coords (volume : Measure Four) volume := by
  refine MeasurePreserving.symm coords.symm.toHomeomorph.toMeasurableEquiv ?_
  have h := (MeasurePreserving.id (volume : Measure ℝ)).prod
    ((MeasurePreserving.id (volume : Measure ℝ)).prod
      (volume_preserving_piFinTwo (fun _ => ℝ)))
  have g := ((MeasurePreserving.id (volume : Measure ℝ)).prod
    (volume_preserving_piFinSuccAbove (n := 2) (fun _ => ℝ) 0)).comp
    ((volume_preserving_piFinSuccAbove (n := 3) (fun _ => ℝ) 0).comp
      (PiLp.volume_preserving_ofLp (Fin 4)))
  exact h.comp g

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def toTest (a : X → ℝ) (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :=
  testOfCompact (Complex.ofReal ∘ a) (Complex.ofRealCLM.contDiff.comp ha)
    (hc.comp_left Complex.ofReal_zero)

def pairTest (α : ℝ → ℝ) (b : Space3 → ℝ)
    (hα : ContDiff ℝ ∞ α) (hc : HasCompactSupport α)
    (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b) : Corr.SpaceTest :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ coords.symm
    (Tests.tensor (toTest α hα hc) (toTest b hb hk))

lemma pair_apply (α : ℝ → ℝ) (b : Space3 → ℝ)
    (hα : ContDiff ℝ ∞ α) (hc : HasCompactSupport α)
    (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b) (q : Four) :
    pairTest α b hα hc hb hk (coords q) = (α q.1 : ℂ) * b q.2 := by
  rw [pairTest,SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    comp_apply,coords.symm_apply_apply]
  rfl

def spatial (b : Space3 → ℝ) (R : H4 → ℂ) (t : ℝ) :=
  ∫ x : Space3, b x • R (coords (t,x))

lemma fubini (α : ℝ → ℝ) (b : Space3 → ℝ)
    (hα : ContDiff ℝ ∞ α) (hc : HasCompactSupport α)
    (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b) (R : H4 → ℂ)
    (hi : Integrable fun v => pairTest α b hα hc hb hk v * R v) :
    Integrable (fun t => α t • spatial b R t) ∧
    (∫ v, pairTest α b hα hc hb hk v * R v) = ∫ t, α t • spatial b R t := by
  let G (v : H4) := pairTest α b hα hc hb hk v * R v
  have ht : Integrable (fun q : Four => G (coords q)) (volume.prod volume) :=
    (coords_volume.integrable_comp (show AEStronglyMeasurable G volume from hi.1)).mpr hi
  have he : (fun t => ∫ x : Space3, G (coords (t,x))) =
      fun t => α t • spatial b R t := by
    funext t
    rw [spatial,← integral_smul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [G,pair_apply,Complex.real_smul,mul_assoc]
  have h₁ := ht.integral_prod_left
  rw [he] at h₁
  refine ⟨h₁,?_⟩
  have h₂ := integral_prod _ ht
  rw [he] at h₂
  exact (coords_volume.integral_comp
    coords.toHomeomorph.toMeasurableEquiv.measurableEmbedding G).symm.trans h₂

/-- The charge at nonreal times. The value assigned on the real axis
is irrelevant to the weak jump. -/
def charge (U V : Dist (n+1)) (i : Fin n) (y : Points n) (b : Space3 → ℝ) (z : ℂ) : ℂ :=
  if z.im < 0 then spatial b (reading U i true (Cone.exponent n y) (-z.im)) z.re
  else spatial b (reading V i false (Cone.exponent n y) z.im) z.re

lemma jump_apply (U V : Dist (n+1)) (i : Fin n) (y : Points n)
    (b : Space3 → ℝ) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    Charge.jump (charge U V i y b) s t =
      spatial b (reading U i true (Cone.exponent n y) s) t -
      spatial b (reading V i false (Cone.exponent n y) s) t := by
  simp [Charge.jump,charge,hs,not_lt.mpr hs.le]

theorem RealLaw.time {U V : Dist (n+1)} {W : Dist n} {i : Fin n}
    {α : ℝ → ℝ} {b : Space3 → ℝ}
    {hα : ContDiff ℝ ∞ α} {hc : HasCompactSupport α}
    {hb : ContDiff ℝ ∞ b} {hk : HasCompactSupport b}
    (h : RealLaw U V W i (pairTest α b hα hc hb hk))
    (hu : Carriers.OnCompact (causal (n+1)) U) (hv : Carriers.OnCompact (causal (n+1)) V)
    {y : Points n} (hy : y ∈ positive n) :
    Tendsto (fun s => ∫ t, α t • Charge.jump (charge U V i y b) s t) (𝓝[>] 0)
      (𝓝 (-deriv (fun t : ℝ => value W (y + t • direction i)) 0)) := by
  let φ := pairTest α b hα hc hb hk
  apply (weak_jump h hu hv hy).congr'
  filter_upwards [reading_integrable i true φ (Cone.damping hy) hu,
    reading_integrable i false φ (Cone.damping hy) hv,self_mem_nhdsWithin] with s h₁ h₂ hs
  obtain ⟨h₃,e₁⟩ := fubini α b hα hc hb hk _ h₁
  obtain ⟨h₄,e₂⟩ := fubini α b hα hc hb hk _ h₂
  simp only [jump_apply U V i y b (show 0 < s from hs),smul_sub,mul_sub]
  rw [integral_sub h₁ h₂,integral_sub h₃ h₄,e₁,e₂]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {L : Type} [AddCommGroup L] [Module ℂ L] {d : Last.Data E} {F : System d L}
  {T : L} {a : Fin n → L} {i : Fin n}

/-- A test family with a common radius. The size of the neighborhood
where the local commutator acts can depend on the time test. -/
def TimeRule (F : System d L) (T B : L) (b : Space3 → ℝ)
    (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b) (R : ℝ) : Prop :=
  ∀ α : ℝ → ℝ, ∀ hα : ContDiff ℝ ∞ α, ∀ hc : HasCompactSupport α,
    tsupport α ⊆ Ioo (-R) R → (∫ t, α t) = 1 →
      LocalRule F T B (pairTest α b hα hc hb hk)

/-- The weak boundary clause of Charge.Slice for the actual readings
of the two field orders, including the normalization and Wick sign. -/
theorem TimeRule.jump (hw : F.Fixed) {b : Space3 → ℝ}
    {hb : ContDiff ℝ ∞ b} {hk : HasCompactSupport b} {R : ℝ}
    (h : TimeRule F T (a i) b hb hk R) {y : Points n} (hy : y ∈ positive n) :
    ∀ α : ℝ → ℝ, ContDiff ℝ ∞ α → HasCompactSupport α →
      tsupport α ⊆ Ioo (-R) R → (∫ t, α t) = 1 →
      Tendsto (fun s => ∫ t, α t • Charge.jump
        (charge (F.scalar (prior a i T)) (F.scalar (later a i T)) i y b) s t)
        (𝓝[>] 0) (𝓝 (-deriv (fun t : ℝ => value (F.scalar a) (y + t • direction i)) 0)) := by
  intro α hα hc hu hv
  exact ((h α hα hc hu hv).matrix.lift hw).time
    (System.support hw _ d.o.Ω) (System.support hw _ d.o.Ω) hy

end SpinGap.Pilot.ChargeBoundary
