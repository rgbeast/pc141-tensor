module

public import CovarianceMain

@[expose] public section

/-! Exponential majorants for shell integrals and the nonnegative
light-cone coordinates of a massive momentum. -/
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

def damping (m a : ℝ) (k : Space3) := Real.exp (-(a * energy m k))

lemma damp_bound (ha : 0 < a) (m : ℝ) (n : ℕ) (k : Space3) :
    Shell.size k ^ n * damping m a k ≤ n.factorial * Real.exp a / a^n := by
  rw [damping,Real.exp_neg,le_div_iff₀ (pow_pos ha n)]
  have hs : 0 ≤ a * Shell.size k := mul_nonneg ha.le (size_pos k).le
  have h := (div_le_iff₀ (by positivity : 0 < (n.factorial:ℝ))).mp (Real.pow_div_factorial_le_exp _ hs n)
  have h' := Real.exp_le_exp.mpr
    (show a * Shell.size k ≤ a + a * energy m k by
      rw [Shell.size,mul_add,mul_one]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (norm_energy m k) ha.le) _)
  rw [Real.exp_add] at h'
  calc
    _ = (a * Shell.size k)^n / Real.exp (a * energy m k) := by rw [mul_pow,div_eq_mul_inv]; ring
    _ ≤ _ := by
      apply (div_le_iff₀ (Real.exp_pos _)).mpr
      refine h.trans ((mul_le_mul_of_nonneg_right h' (by positivity)).trans_eq ?_)
      ring

lemma damp_rapid (ha : 0 < a) (m : ℝ) :
    Rapid (fun k => (damping m a k : ℂ)) := by
  refine ⟨Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    (continuous_const.mul (FreeScalar.energy_cont m)).neg),fun n => ⟨(n.factorial:ℝ) * Real.exp a / a^n,?_,fun k => ?_⟩⟩
  · exact div_nonneg (mul_nonneg (Nat.cast_nonneg n.factorial) (Real.exp_pos a).le)
      (pow_pos ha n).le
  rw [Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ damping m a k from (Real.exp_pos _).le)]
  exact damp_bound ha m n k

lemma damp_int (ha : 0 < a) (m : ℝ) : Integrable (damping m a) (σ m) := by
  simpa only [Complex.ofReal_re] using! ((damp_rapid ha m).integrable (σ m)).re

def plus (m : ℝ) (d : Axis) (k : Space3) := (energy m k + dot d.e k)/2
def minus (m : ℝ) (d : Axis) (k : Space3) := (energy m k - dot d.e k)/2

lemma signs (m : ℝ) (d : Axis) (k : Space3) :
    0 ≤ plus m d k ∧ 0 ≤ minus m d k := by
  have he := Tensor.component_le d (Covariance.four_future m k)
  rw [four,dot_neg'',abs_neg] at he
  unfold plus minus
  exact ⟨div_nonneg (by linarith [(abs_le.mp he).1]) zero_le_two,
    div_nonneg (sub_nonneg.mpr (abs_le.mp he).2) zero_le_two⟩

lemma plus_minus (m : ℝ) (d : Axis) (k : Space3) :
    plus m d k + minus m d k = energy m k := by unfold plus minus; ring

lemma plus_cont (m : ℝ) (d : Axis) : Continuous (plus m d) :=
  ((FreeScalar.energy_cont m).add (by unfold dot; fun_prop)).div_const _

lemma minus_cont (m : ℝ) (d : Axis) : Continuous (minus m d) :=
  ((FreeScalar.energy_cont m).sub (by unfold dot; fun_prop)).div_const _

end SpinGap.Pilot.Causal
