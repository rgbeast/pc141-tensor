module

public import CausalWedge

@[expose] public section

/-! Holomorphic continuation under the shell integral. The derivative
is dominated locally by energy times an exponentially damped function. -/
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

variable {A B : ℂ}

def speed (B z : ℂ) := B * (-(z^2)⁻¹)

lemma control (hz : z ∈ wedge A B) :
    ∃ a b : ℝ, 0 < a ∧ ‖A‖ ≤ b ∧
      ∀ᶠ w in 𝓝 z, w ≠ 0 ∧ (A*w).re ≤ -a ∧ (B*w⁻¹).re ≤ -a ∧ ‖speed B w‖ ≤ b := by
  have h₁ := hz.1
  have h₂ := reciprocal hz
  let a := -(max (A*z).re (B*z⁻¹).re) / 2
  have ha : 0 < a := half_pos (neg_pos.mpr (max_lt h₁ h₂))
  let b := max ‖A‖ ‖speed B z‖ + 1
  have hb : ‖A‖ ≤ b := by dsimp only [b]; linarith [le_max_left ‖A‖ ‖speed B z‖]
  have hu : ‖speed B z‖ < b := by dsimp only [b]; linarith [le_max_right ‖A‖ ‖speed B z‖]
  have hv : (A*z).re < -a ∧ (B*z⁻¹).re < -a := by
    dsimp only [a] at *
    constructor <;> linarith [le_max_left (A*z).re (B*z⁻¹).re,le_max_right (A*z).re (B*z⁻¹).re]
  have hn := nonzero hz
  have ht : ContinuousAt (fun w => (A*w).re) z :=
    (Complex.continuous_re.comp (continuous_const.mul continuous_id)).continuousAt
  have hc : ContinuousAt (fun w => (B*w⁻¹).re) z :=
    Complex.continuous_re.continuousAt.comp
      (continuousAt_const.mul (continuousAt_id.inv₀ hn))
  have hd : ContinuousAt (fun w => ‖speed B w‖) z :=
    (continuousAt_const.mul ((continuousAt_id.pow 2).inv₀ (pow_ne_zero _ hn)).neg).norm
  refine ⟨a,b,ha,hb,?_⟩
  filter_upwards [eventually_ne_nhds hn,ht.eventually (gt_mem_nhds hv.1),
    hc.eventually (gt_mem_nhds hv.2),hd.eventually (gt_mem_nhds hu)] with w hw hw₁ hw₂ hw₃
  exact ⟨hw,le_of_lt hw₁,le_of_lt hw₂,le_of_lt hw₃⟩

lemma path_diff (m : ℝ) (d : Axis) (hz : z ∈ wedge A B) :
    DifferentiableAt ℂ (path m d A B) z := by
  obtain ⟨a,b,ha,hb,hh⟩ := control hz
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp (show {w | w ≠ 0 ∧ (A*w).re ≤ -a ∧
    (B*w⁻¹).re ≤ -a ∧ ‖speed B w‖ ≤ b} ∈ 𝓝 z from hh)
  have he := hh.self_of_nhds
  let F (w : ℂ) := kernel m d (A*w) (B*w⁻¹)
  let F' (w : ℂ) (k : Space3) := F w k * linear m d A (speed B w) k
  have hi : Integrable (F z) (σ m) := kernel_int ha he.2.1 he.2.2.1 m d
  have hm : AEStronglyMeasurable (F' z) (σ m) :=
    ((kernel_cont m d _ _).mul (linear_cont m d _ _)).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (Metric.ball_mem_nhds z hε)
    (Eventually.of_forall (fun w => (kernel_cont _ _ _ _).aestronglyMeasurable))
    hi hm ?_ (damp_moment ha m b) ?_).2.differentiableAt
  · exact ae_of_all _ fun k w hw => by
      dsimp only [F']
      rw [norm_mul]
      exact mul_le_mul (kernel_bound (hs hw).2.1 (hs hw).2.2.1 _ _ _)
        (linear_bound hb (hs hw).2.2.2 _ _ _) (norm_nonneg _) (Real.exp_pos _).le
  exact ae_of_all _ fun k w hw => kernel_deriv m d k (hs hw).1 _ _

theorem path_analytic (m : ℝ) (d : Axis) (A B : ℂ) :
    AnalyticOnNhd ℂ (path m d A B) (wedge A B) :=
  fun _ hz => (show DifferentiableOn ℂ (path m d A B) (wedge A B) from
    fun _ h => (path_diff m d h).differentiableWithinAt).analyticAt ((wedge_open _ _).mem_nhds hz)

end SpinGap.Pilot.Causal
