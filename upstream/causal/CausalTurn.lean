module

public import CausalBoost

@[expose] public section

/-! Rotation of the boost parameter to i gives a uniform integrable
bound and a real limiting value for every spacelike separation. -/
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

def arg (s t : ℝ) : ℂ := -↑s + ↑t * I

def turned (m : ℝ) (d : Axis) (t r s : ℝ) :=
  path m d (arg s (t+r)) (arg s (t-r)) I

lemma re_arg (t s : ℝ) : (arg s t * I).re = -t := by simp [arg]

lemma re_arg' (t s : ℝ) : (arg s t * I⁻¹).re = t := by
  rw [Complex.inv_I,mul_neg,Complex.neg_re,re_arg,neg_neg]

lemma arg_wedge (hs : 0 < s) (h : |t| < r) :
    (1:ℂ) ∈ wedge (arg s (t+r)) (arg s (t-r)) ∧
    I ∈ wedge (arg s (t+r)) (arg s (t-r)) := by
  constructor
  · simp [wedge,arg,hs]
  change (arg s (t+r) * I).re < 0 ∧ (arg s (t-r) * conj I).re < 0
  rw [re_arg,Complex.conj_I,← Complex.inv_I,re_arg']
  constructor <;> linarith [(abs_lt.mp h).1,(abs_lt.mp h).2]

lemma turn_bound (ha : a ≤ r - |t|) (m : ℝ) (d : Axis) (s : ℝ) (k : Space3) :
    ‖kernel m d (arg s (t+r)*I) (arg s (t-r)*I⁻¹) k‖ ≤ damping m a k := by
  apply kernel_bound
  · rw [re_arg]; linarith [neg_le_abs t]
  rw [re_arg']; linarith [le_abs_self t]

lemma turned_bound (ha : 0 < a) (ht : a ≤ r - |t|) (m : ℝ) (d : Axis) (s : ℝ) :
    ‖turned m d t r s‖ ≤ ∫ k, damping m a k ∂σ m :=
  (norm_integral_le_integral_norm _).trans
    (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (damp_int ha _)
      (ae_of_all _ (turn_bound ht m d s)))

lemma turned_cont (ht : |t| < r) (m : ℝ) (d : Axis) :
    Continuous (turned m d t r) := by
  unfold turned path
  refine continuous_of_dominated (fun s => (kernel_cont _ _ _ _).aestronglyMeasurable)
    (fun s => ae_of_all _ (turn_bound (le_refl (r - |t|)) m d s))
    (damp_int (sub_pos.mpr ht) _) (ae_of_all _ fun k => ?_)
  unfold kernel linear arg
  fun_prop

lemma turned_real (m : ℝ) (d : Axis) (t r : ℝ) :
    conj (turned m d t r 0) = turned m d t r 0 := by
  unfold turned path
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with k
  simp only [kernel,linear,arg,Complex.ofReal_zero,neg_zero,zero_add,Complex.inv_I,
    mul_assoc,Complex.I_mul_I,mul_neg,neg_neg,← Complex.exp_conj,map_add,map_mul,
    Complex.conj_ofReal,map_neg,map_one]

end SpinGap.Pilot.Causal
