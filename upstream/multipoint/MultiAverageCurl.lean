module

public import MultiTimeCurl

@[expose] public section

/-! The trace-free curl and the two discrete vacuum sums commute with compact smearing. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Multi
open Profile Tube
open Flux (Ix)
variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]

def integrateContinuous : C(Y,ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∫ y, f y ∂μ
  map_add' f g := integral_add (compact_int μ f.continuous) (compact_int μ g.continuous)
  map_smul' a f := integral_smul a (fun y => f y)

def atContinuous (y : Y) : C(Y,ℂ) →ₗ[ℂ] ℂ where
  toFun f := f y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma average_adjust (c : Y → ℂ) (f : Y → Jet ℂ)
    (h : ∀ i j k, Continuous (fun y => c y * f y i j k)) (i j k : Ix) :
    Continuous (fun y => c y * adjust (f y) i j k) ∧
    adjust (fun a b d => ∫ y, c y * f y a b d ∂μ) i j k =
      ∫ y, c y * adjust (f y) i j k ∂μ := by
  let g : Jet C(Y,ℂ) := fun a b d => ⟨_,h a b d⟩
  have h' : (fun y => c y * adjust (f y) i j k) = ⇑(adjust g i j k) := by
    funext y
    change LinearMap.mul ℂ ℂ (c y) (adjust (f y) i j k) = atContinuous y (adjust g i j k)
    rw [map_adjust,map_adjust]
    rfl
  rw [h']
  exact ⟨(adjust g i j k).continuous,(map_adjust (integrateContinuous μ) g i j k).symm⟩

variable [SecondCountableTopology Y]

def flagPart (f : Copies Y → ℂ) (b c : Bool) (p : Y × Y) := f ((p.1,b),(p.2,c))

lemma flag_integral {f : Copies Y → ℂ} (hf : Continuous f) :
    (∫ p, f p ∂doubles μ) =
      ((∫ p, flagPart f true true p ∂μ.prod μ) + (∫ p, flagPart f true false p ∂μ.prod μ)) +
      ((∫ p, flagPart f false true p ∂μ.prod μ) + (∫ p, flagPart f false false p ∂μ.prod μ)) := by
  have hi := compact_int (doubles μ) hf
  have h (b c : Bool) : Integrable (flagPart f b c) (μ.prod μ) :=
    compact_int _ (hf.comp ((continuous_fst.prodMk continuous_const).prodMk
      (continuous_snd.prodMk continuous_const)))
  have he (x : Y) (b : Bool) : (∫ p, f ((x,b),p) ∂WithVacuum μ) =
      (∫ z, flagPart f b true (x,z) ∂μ) + (∫ z, flagPart f b false (x,z) ∂μ) := by
    have hc (c : Bool) : Integrable (fun z => flagPart f b c (x,z)) μ :=
      compact_int _ (hf.comp (f := fun z : Y => ((x,b),(z,c)))
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
    have ht : Integrable (fun p => f ((x,b),p)) (WithVacuum μ) :=
      compact_int _ (hf.comp (continuous_const.prodMk continuous_id))
    rw [integral_prod _ ht,
      ← integral_add (hc true) (hc false)]
    exact integral_congr_ae (ae_of_all _ (fun y => bool_integral _))
  rw [integral_prod _ hi,integral_prod _ hi.integral_prod_left]
  simp_rw [bool_integral,he,integral_prod _ (h _ _)]
  rw [← integral_add (h true true).integral_prod_left (h true false).integral_prod_left,
      ← integral_add (h false true).integral_prod_left (h false false).integral_prod_left]
  exact integral_add ((h true true).integral_prod_left.add (h true false).integral_prod_left)
    ((h false true).integral_prod_left.add (h false false).integral_prod_left)

end SpinGap.Pilot.Multi

namespace SpinGap.Pilot.Wightman.Multiplet.Contains
open Profile Tube
open Multi
open Fields (Args turn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : Wightman.System d L} {n : ℕ}
    {Tag : Type} {r : Tag → ℕ} {M : Multiplet W r} {A : StressTensor W} (J : M.Contains A)
open Operator
open Flux (Ix)

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    {P : Y → Config r} {c : Y → ℂ} {q : Four}

theorem average_curl (hw : W.Fixed) (h : Moving P) (hc : Continuous c)
    (hp : ∀ y, Simple (P y)) (hq : ∀ y, q ∈ Off (P y)) (i j k : Ix) :
    Continuous (fun y => c y * stressCurl (J.component (P y)) i j k q) ∧
      stressCurl (J.wide μ P c) i j k q =
        ∫ y, c y * stressCurl (J.component (P y)) i j k q ∂μ := by
  let f (y : Y) := stressJet (J.component (P y)) q
  have he (i j k : Ix) :
      Continuous (fun y => c y * f y i j k) ∧
        Flux.dg i (J.wide μ P c j k) q = ∫ y, c y * f y i j k ∂μ := by
    let g (z : Four) (t : Y) := c t * J.component (P t) j k z
    have ht := J.good_near hw h hc hp hq j k
    have hh : (fun y => c y * f y i j k) = fun y => Flux.dg i (fun z => g z y) q := by
      funext y
      exact (scaled_dg (J.component_analytic hw (hp y) j k q (hq y)).differentiableAt (c y) i).symm
    rw [hh]
    exact ⟨(ContinuousLinearMap.apply ℝ ℂ (Flux.axis i)).continuous.comp
      (section_cont (f := Partial g) (q := q) (fun y => (ht y).self_of_nhds.2.1)),
      integrate_dg μ ht i⟩
  have ha := average_adjust μ c f (fun a b d => (he a b d).1) i j k
  refine ⟨ha.1,Eq.trans ?_ ha.2⟩
  apply congrArg (fun t => adjust t i j k)
  funext a b d
  exact (he a b d).2

theorem profile_curl [SecondCountableTopology Y] (hw : W.Fixed) (h : Moving P)
    (hc : Continuous c) (hp : ∀ y, Upper (P y)) {s : ℝ}
    (hs : 2 ≤ s) (hq : |q.1| < 1) (i j k : Ix) :
    Continuous (fun p => weights M P c p * stressCurl (J.component (pairs P s p)) i j k q) ∧
      J.K μ P c s i j k q = ∫ p,
        weights M P c p * stressCurl (J.component (pairs P s p)) i j k q ∂doubles μ :=
  J.average_curl (doubles μ) hw (h.pairs s) (weights_cont M hw h hc hp)
    (simple_pairs hp (by linarith : 0 ≤ s)) (off_locus q (slab_off hp hs hq)) i j k

end SpinGap.Pilot.Wightman.Multiplet.Contains

namespace SpinGap.Pilot.Multi

/-- The order of subtractions is the one used by the spectral criterion. -/
def subtractVacuum (w : Bool → Bool → ℂ) :=
  (w false false - w true false) - (w false true - w true true)

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ] [SecondCountableTopology Y]

theorem signed_integral {f : Copies Y → ℂ} (hf : Continuous f)
    (g : Bool → Bool → Y × Y → ℂ)
    (hg : ∀ b c p, flagPart f b c p = if b = c then g b c p else -g b c p) :
    (∫ p, f p ∂doubles μ) =
      subtractVacuum (fun b c => ∫ p, g b c p ∂μ.prod μ) := by
  rw [flag_integral μ hf]
  simp only [hg,ite_true,Bool.false_eq_true,Bool.true_eq_false,ite_false,
    integral_neg,subtractVacuum]
  ring

end SpinGap.Pilot.Multi

namespace SpinGap.Pilot.Wightman.Multiplet.Contains
open Profile Tube
open Multi
open Fields (Args turn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : Wightman.System d L} {n : ℕ}
    {Tag : Type} {r : Tag → ℕ} {M : Multiplet W r} {A : StressTensor W} (J : M.Contains A)
open Operator
open Flux (Ix)


variable (φ : Smear (n+1)) (u : Fin (n+1) → Args r)
def twoWeights (φ : Smear (n+1)) (p : Window φ × Window φ) : ℂ :=
  conj (density φ p.1) * density φ p.2

def testedCurl (s : ℝ) (q : Four) (i j k : Ix) (b c : Bool) (p : Window φ × Window φ) :=
  twoWeights φ p * J.curlBlocks u i j k b c (atOrigin s p.1.val p.2.val q)

theorem time_profile (hw : W.Fixed) {s : ℝ} {q : Four}
    (hs : 2 ≤ s) (hq : |q.1| < 1) (i j k : Ix) :
    J.K (domainMeasure φ) (gapWord φ u) (density φ) s i j k q =
      subtractVacuum (fun b c => ∫ p, J.testedCurl φ u s q i j k b c p
        ∂(domainMeasure φ).prod (domainMeasure φ)) := by
  obtain ⟨hc,he⟩ := J.profile_curl (domainMeasure φ) hw (word_moves φ u) (density_cont φ)
    (word_upper φ u) hs hq i j k
  rw [he]
  apply signed_integral _ hc
  intro b c p
  simp only [testedCurl, J.curl_reading u φ _ _ _ _ hw hs hq,flagPart,weights,coefficients,
    twoWeights,projectionWeight]
  cases b <;> cases c <;> simp [pick,factor] <;> ring

end SpinGap.Pilot.Wightman.Multiplet.Contains
