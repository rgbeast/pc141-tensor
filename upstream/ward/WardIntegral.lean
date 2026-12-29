module

public import WardSlice

@[expose] public section

open scoped ContDiff

/-! Convert the time integral to the negative compact Euclidean flux.
The exceptional time is a Lebesgue null set. -/
open MeasureTheory Set Filter Topology Function
open scoped Real InnerProductSpace
noncomputable section
namespace SpinGap.Pilot.ChargeBoundary
open Profile Tube
variable {n : ℕ}
open Wightman
open Fields (Args)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {d : Last.Data E} {F : System d L}
    {Tag : Type} {r : Tag → ℕ} {M : Multiplet F r} {A : StressTensor F}
open Multi
open Flux (Ix)

local instance volume2 : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)

local instance volume3 : (volume : Measure Space3).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure (ℝ × ℝ))

local instance volume4 : (volume : Measure Four).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure Space3)

lemma slice_integral {f : Four → ℂ} (hf : Integrable f) (p : Four) :
    Integrable (fun t : ℝ => ∫ x : Space3, f (p + (t,x))) ∧
    (∫ t : ℝ, ∫ x : Space3, f (p + (t,x))) = ∫ z, f z := by
  have hi : Integrable (fun z : Four => f (p+z)) (volume.prod volume) :=
    ((measurePreserving_add_left volume p).integrable_comp hf.aestronglyMeasurable).mpr hf
  exact ⟨hi.integral_prod_left,(integral_prod _ hi).symm.trans (integral_add_left_eq_self f p)⟩

lemma sliced_flux (J : M.Contains A) (hw : F.Fixed) {P : Config r} (hp : Simple P)
    {χ : Four → ℝ} (h : FlatCut P χ) (p : Four) :
    (∫ t : ℝ, ∑ c : Ix, ∫ x : Space3, term J P χ c (p+(t,x))) = pointFlux J P χ := by
  have ht (c) := slice_integral (term_int J hw hp h c) p
  rw [integral_finsetSum _ (fun c _ => (ht c).1)]
  exact Finset.sum_congr rfl (fun c _ => (ht c).2)

lemma vertical_support (g D : ℂ → ℂ) {θ : ℝ → ℝ} {ρ : ℝ}
    (hs : tsupport θ ⊆ Ioo (-ρ) ρ) :
    support (verticalFlux g D θ) ⊆ Ioc (-ρ) ρ := by
  intro t ht
  have he : t ∈ tsupport θ := by
    by_contra hn
    exact ht (outside g D hn).eq_of_nhds
  exact ⟨(hs he).1,(hs he).2.le⟩

theorem vertical_integral (J : M.Contains A) (hw : F.Fixed) (u : Fin n → Args r)
    {q : Points n} (hq : ordered q) {i : Fin n} {a : Four} {θ : ℝ → ℝ}
    {b : Space3 → ℝ} {ρ : ℝ} (h : Fits i a q θ) (hθ : ContDiff ℝ ∞ θ)
    (hb : ContDiff ℝ ∞ b) (hs : tsupport θ ⊆ Ioo (-ρ) ρ)
    (hc : FlatCut (pack u q) (cylinder (q i) θ b)) (v : ℂ) :
    (∫ t in (-ρ)..ρ, verticalFlux (fieldCharge A (M.label ∘ u) i (gaps a q) b)
      (extend (rim A (M.label ∘ u) i (gaps a q) b) v) θ t) =
      -pointFlux J (pack u q) (cylinder (q i) θ b) := by
  have hp := (simple_pack (u := u)).mpr (injective_of_order hq)
  rw [intervalIntegral.integral_eq_integral_of_support_subset (vertical_support _ _ hs),
    ← sliced_flux J hw hp hc (q i),← integral_neg]
  apply integral_congr_ae
  have hz : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
  filter_upwards [hz] with t hn
  exact vertical_slice J hw u hq h hn hθ hb v

end SpinGap.Pilot.ChargeBoundary
