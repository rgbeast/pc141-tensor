module

public import CausalKernel

@[expose] public section

/-! An open convex domain in the complex multiplicative boost parameter.
The second defining half-plane controls the reciprocal parameter. -/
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

def wedge (A B : ℂ) := {z : ℂ | (A*z).re < 0 ∧ (B*conj z).re < 0}

lemma wedge_open (A B : ℂ) : IsOpen (wedge A B) :=
  (isOpen_lt (Complex.continuous_re.comp (continuous_const.mul continuous_id))
    continuous_const).inter
    (isOpen_lt (Complex.continuous_re.comp (continuous_const.mul Complex.continuous_conj))
      continuous_const)

lemma wedge_convex (A B : ℂ) : Convex ℝ (wedge A B) := by
  intro x hx y hy a b ha hb hab
  have h {c d : ℝ} (hc : c < 0) (hd : d < 0) : a*c + b*d < 0 := by
    rcases ha.eq_or_lt with ha|ha
    · rw [← ha] at hab ⊢
      simp only [zero_add] at hab
      simpa only [hab,zero_mul,one_mul,zero_add] using! hd
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ha hc)
      (mul_nonpos_of_nonneg_of_nonpos hb hd.le)
  have hr (s : ℝ) (u : ℂ) : ((s:ℂ) * u).re = s * u.re := by simp
  constructor
  · simp only [Complex.real_smul,mul_add,mul_left_comm A (↑a),mul_left_comm A (↑b),
      Complex.add_re,hr]
    exact h hx.1 hy.1
  · simp only [Complex.real_smul,map_add,map_mul,Complex.conj_ofReal,mul_add,
      mul_left_comm B (↑a),mul_left_comm B (↑b),Complex.add_re,hr]
    exact h hx.2 hy.2

lemma nonzero (hz : z ∈ wedge A B) : z ≠ 0 := fun he => by
  have h := hz.1
  simp [he] at h

lemma reciprocal (hz : z ∈ wedge A B) : (B*z⁻¹).re < 0 := by
  have hp := Complex.normSq_pos.mpr (nonzero hz)
  have h := hz.2
  rw [← div_eq_mul_inv,Complex.div_re,← add_div]
  apply div_neg_of_neg_of_pos _ hp
  simpa only [Complex.mul_re,Complex.conj_re,Complex.conj_im,mul_neg,sub_neg_eq_add] using! h

def path (m : ℝ) (d : Axis) (A B : ℂ) (z : ℂ) :=
  ∫ k, kernel m d (A*z) (B*z⁻¹) k ∂σ m

lemma kernel_deriv (m : ℝ) (d : Axis) (k : Space3) (hz : z ≠ 0) (A B : ℂ) :
    HasDerivAt (fun w => kernel m d (A*w) (B*w⁻¹) k)
      (kernel m d (A*z) (B*z⁻¹) k * linear m d A (B * (-(z^2)⁻¹)) k) z := by
  have h₁ := ((hasDerivAt_id z).const_mul A).mul_const (↑(plus m d k):ℂ)
  have h₂ := ((hasDerivAt_inv hz).const_mul B).mul_const (↑(minus m d k):ℂ)
  simpa only [mul_one,id_eq,kernel,linear] using! (h₁.add h₂).cexp

end SpinGap.Pilot.Causal
