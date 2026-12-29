module

public import LimitsTests

@[expose] public section

/-! A shrinking spectral test bounds the weight at the origin from
above at each fixed scale. No uniform gap is needed. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Limits
open Profile Last Last.Bochner
open Reconstruction Wightman
open Corr (SpaceTest)
variable {L : Type} [AddCommGroup L] [Module ℂ L]
    {R : Labels L} {W : Functionals L} {X : ℕ → Functionals L}
    {A : L →ₛₗ[starRingEnd ℂ] L} {w : Words L → ℂ}
open Criterion Cluster
variable {S : Set H4} {f g : SpaceTest} {p q : Words L}
open Reeh Wightman.FieldsOn
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {V : Cyclic W.kernel E} {D : ℝ} {G : Set L} {U : Set H4} {N : ℕ}

variable {u : E} {r : ℝ}

lemma test_eq (h : Regular M u) (hr : 0 < r) :
    (average (pair M u u) r).re = ∫ p, plate (r • p) ∂h.lawMeasure := by
  have hx := read_window M u plate 0 (inv_pos.mpr hr)
  rw [h.compact_eval _ (window_support _ _),window_origin] at hx
  have he : (∫ p, (plate (r • p) : ℂ) ∂h.lawMeasure) = average (pair M u u) r := by
    simpa only [D.complex_at,dilate,localAverage,inv_inv,zero_add] using! hx
  rw [← he]
  exact congrArg Complex.re (integral_ofReal (𝕜 := ℂ) (μ := h.lawMeasure)
    (f := fun p => plate (r • p)))

lemma atom_bound (h : Regular M u) (hr : 0 < r) :
    ‖h.bochner.cut origin‖^2 ≤ (average (pair M u u) r).re := by
  rw [h.bochner.cut_norm,test_eq h hr,← Measure.real_def,← integral_indicator_one (μ := h.lawMeasure) origin]
  apply integral_mono
  · exact (integrable_const _).indicator origin
  · have hp : Continuous (fun p : H4 => plate (r • p)) :=
      plate.cont.comp (show Continuous (fun p : H4 => r • p) by fun_prop)
    refine (integrable_const (μ := h.lawMeasure) (1:ℝ)).mono'
      hp.aestronglyMeasurable ?_
    filter_upwards with p
    change ‖plate (r • p)‖ ≤ 1
    rw [Real.norm_of_nonneg (plate_nonneg _)]
    exact plate_le _
  intro p
  by_cases hp : p = 0
  · simp [hp,plate_one (p := 0) (by simp)]
  simpa [hp] using! plate_nonneg (r • p)

lemma limit_average (h : Regular M u) :
    Tendsto (fun r : ℝ => (average (pair M u u) r).re) atTop (𝓝 (‖h.bochner.cut origin‖^2)) := by
  have he : ⟪h.bochner.cut origin,u⟫_ℂ = (↑(‖h.bochner.cut origin‖^2):ℂ) := by
    rw [← inner_conj_symm,h.bochner.cut_diag,h.bochner.cut_norm]
    simp
  have ht := average_limit h
  rw [he] at ht
  exact (Complex.continuous_re.tendsto _).comp ht

end SpinGap.Pilot.Limits
