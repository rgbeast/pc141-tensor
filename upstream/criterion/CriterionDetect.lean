module

public import CriterionMask

@[expose] public section

/-! An exact scalar for an open spectral exclusion. Positivity rules out
cancellation between different momenta in the same window. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Criterion
open Profile Last Last.Bochner
open Corr (SpaceTest)
open Reeh
variable {f g : SpaceTest} {S : Set H4} {p : H4}
open Cluster
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {u v : E} {μ : Measure H4}

def reading (g : SpaceTest) (c : H4 → ℂ) : ℝ := (∫ x, g x * c x).re

lemma response_integrable [IsFiniteMeasure μ] (g : SpaceTest) :
    Integrable (fun p => response p g) μ :=
  (integrable_const _).mono' (response_continuous g).aestronglyMeasurable
    (Eventually.of_forall fun p => response_bound p g)

omit [CompleteSpace E] in
lemma reading_eq [IsFiniteMeasure μ] (h : Law M u μ) (g : SpaceTest) :
    reading g (pair M u u) = ∫ p, (response p g).re ∂μ := by
  exact ((integral_re (response_integrable (μ := μ) g)).trans
    (congrArg Complex.re (integrate_response h g))).symm

namespace Mask
variable (hg : Mask S g)
include hg

omit [CompleteSpace E] in
lemma reading_real [IsFiniteMeasure μ] (h : Law M u μ) :
    (∫ x, g x * pair M u u x) = ↑(reading g (pair M u u)) := by
  rw [reading_eq h]
  refine (integrate_response h g).symm.trans (Eq.trans ?_
    (integral_ofReal (𝕜 := ℂ) (μ := μ) (f := fun p => (response p g).re)))
  apply integral_congr_ae
  filter_upwards with p
  exact Complex.ext rfl (hg.real p)

omit [CompleteSpace E] in
theorem measure_zero [IsFiniteMeasure μ] (h : Law M u μ) :
    reading g (pair M u u) = 0 ↔ μ S = 0 := by
  rw [reading_eq h,integral_eq_zero_iff_of_nonneg
    (show 0 ≤ (fun p => (response p g).re) from hg.nonneg) (response_integrable g).re,
    measure_eq_zero_iff_ae_notMem]
  constructor
  · intro h
    filter_upwards [h] with p hp
    exact fun hv => (hg.positive p hv).ne' hp
  · intro h
    filter_upwards [h] with p hp
    exact congrArg Complex.re (hg.outside p hp)

theorem nonnegative (h : Regular M u) : 0 ≤ reading g (pair M u u) := by
  rw [reading_eq h.bochner]
  exact integral_nonneg hg.nonneg

theorem detects (h : Regular M u) :
    reading g (pair M u u) = 0 ↔ SpectralZero (pair M u u) S :=
  (hg.measure_zero h.bochner).trans (h.spectral_zero_iff hg.open_set).symm

theorem independent {g' : SpaceTest} (hg' : Mask S g') (h : Regular M u) :
    reading g (pair M u u) = 0 ↔ reading g' (pair M u u) = 0 :=
  (hg.detects h).trans (hg'.detects h).symm

end Mask

end SpinGap.Pilot.Criterion
