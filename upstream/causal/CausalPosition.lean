module

public import CausalBoundary

@[expose] public section

/-! Convergence in position space on a compact spacelike support.
This step uses uniformity up to zero damping. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Causal
open Profile Last Last.Bochner
open Shell Fock Reconstruction
open Corr (SpaceTest)
open Flux (Ix)
open Complex (I)
open Pairing (dot)
open FreeScalar (energy)
open Covariance (four)
variable {m s t r a b : ℝ} {d : Axis} {k : Space3} {z : ℂ} {x : H4}

variable {f : SpaceTest}

def position (m : ℝ) (f : SpaceTest) (s : ℝ) :=
  ∫ x, f x * (propagator m s x - propagator m s (-x))

theorem position_limit (hm : 0 < m) (hf : HasCompactSupport ⇑f)
    (hx : ∀ x ∈ tsupport f, square x < 0) :
    Tendsto (position m f) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨a,ha,he⟩ := uniform_margin hf hx
  let C := ∫ k, damping m a k ∂σ m
  have hz : (∫ _ : H4, (0:ℂ)) = 0 := integral_zero _ _
  rw [← hz]
  unfold position
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖ * (C+C)) _ _
    (f.integrable.norm.mul_const (C+C))
  · filter_upwards with x
    by_cases h : x ∈ tsupport f
    · simpa only [mul_zero] using! (tendsto_const_nhds (x := f x)).mul (boundary hm (hx x h))
    simp only [image_eq_zero_of_notMem_tsupport h,zero_mul,tendsto_const_nhds]
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have h := prop_cont (show 0 < s from hs) m
    exact (f.continuous.mul (h.sub (h.comp continuous_neg))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards with x
    by_cases h : x ∈ tsupport f
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
      rw [prop_opposite,RCLike.norm_conj]
      exact add_le_add (prop_bound hm hs ha (he x h)) (prop_bound hm hs ha (he x h))
    simp [image_eq_zero_of_notMem_tsupport h]

end SpinGap.Pilot.Causal
