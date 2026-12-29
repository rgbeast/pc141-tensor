module

public import CausalDamping

@[expose] public section

/-! Two light-cone coordinates separate the decay estimates from the
complex parameter. The same bound controls every direction. -/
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

variable {A B C D : ℂ}

def linear (m : ℝ) (d : Axis) (A B : ℂ) (k : Space3) :=
  A * ↑(plus m d k) + B * ↑(minus m d k)
def kernel (m : ℝ) (d : Axis) (A B : ℂ) (k : Space3) := Complex.exp (linear m d A B k)

lemma linear_cont (m : ℝ) (d : Axis) (A B : ℂ) : Continuous (linear m d A B) :=
  (continuous_const.mul (Complex.continuous_ofReal.comp (plus_cont _ _))).add
    (continuous_const.mul (Complex.continuous_ofReal.comp (minus_cont _ _)))

lemma kernel_cont (m : ℝ) (d : Axis) (A B : ℂ) : Continuous (kernel m d A B) :=
  (linear_cont m d A B).cexp

lemma kernel_bound (hA : A.re ≤ -a) (hB : B.re ≤ -a) (m : ℝ) (d : Axis) (k : Space3) :
    ‖kernel m d A B k‖ ≤ damping m a k := by
  rw [kernel,Complex.norm_exp,damping,Real.exp_le_exp,← plus_minus m d,← neg_mul,mul_add]
  simp only [linear,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]
  exact add_le_add (mul_le_mul_of_nonneg_right hA (signs _ _ _).1)
    (mul_le_mul_of_nonneg_right hB (signs _ _ _).2)

lemma linear_bound (hC : ‖C‖ ≤ b) (hD : ‖D‖ ≤ b) (m : ℝ) (d : Axis) (k : Space3) :
    ‖linear m d C D k‖ ≤ b * energy m k := by
  apply le_trans (norm_add_le _ _)
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (signs m d k).1,Real.norm_of_nonneg (signs m d k).2,
    ← plus_minus m d,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right hC (signs _ _ _).1)
    (mul_le_mul_of_nonneg_right hD (signs _ _ _).2)

lemma damp_moment (ha : 0 < a) (m : ℝ) (b : ℝ) :
    Integrable (fun k => damping m a k * (b * energy m k)) (σ m) := by
  have hg : Growth (fun k => (energy m k : ℂ)) := line_growth m 0
  have hi := ((damp_rapid ha m).times ((Growth.const (↑b:ℂ)).mul hg)).integrable (σ m)
  simpa only [← Complex.ofReal_mul,Complex.ofReal_re] using! hi.re

lemma kernel_int (ha : 0 < a) (hA : A.re ≤ -a) (hB : B.re ≤ -a) (m : ℝ) (d : Axis) :
    Integrable (kernel m d A B) (σ m) :=
  (damp_int ha m).mono' (kernel_cont m d A B).aestronglyMeasurable
    (ae_of_all _ (kernel_bound hA hB m d))

end SpinGap.Pilot.Causal
