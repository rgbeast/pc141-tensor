module

public import NormalizationExpand

@[expose] public section

/-! The Fourier transform of the expanding plateau is an approximate
identity on bounded continuous functions. Its absolute mass is uniform. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Normalization
open Profile Last Last.Bochner
open Shell Fock Reconstruction
open Corr (SpaceTest)
open Flux (Ix)
open Complex (I)
open Pairing (dot)
open FreeScalar (energy)
open FreeScalar (Pair)
variable {K : Pair → ℂ} {A : Fock.Kernel}
variable {m : ℝ} {i j : Ix} {k p : Space3} {x : H4} {n : ℕ}
open Wightman Causal Locality
open ChargeBoundary (Plateau NearZero)
open Reeh (Window response response_apply Inside)
open Dynamics (xyz)
variable {q : Window} {a : ℝ}
attribute [local instance] volumeSpace
variable {u v : Fock.State} {α β : Space3 → ℂ} {f g : SpaceTest} {l : Fock.Momenta}
variable {C : ℝ} {F : Space3 → ℂ} {B : Pair → ℂ} {L : Pair → H4}

def sample (q : Window) (n : ℕ) (F : Space3 → ℂ) :=
  ∫ z, space (expand q n) z * F z ∂dx

def total (q : Window) := ∫ z, ‖space q z‖ ∂dx
def constant : ℂ := Complex.ofReal ((2*Real.pi)^3)

lemma sample_bound (q : Window) (n : ℕ) (h : ∀ z, ‖F z‖ ≤ C) :
    ‖sample q n F‖ ≤ total q * C := by
  rw [sample,cancel_volume,total,← integral_mul_const]
  apply norm_integral_le_of_norm_le ((space_int q).norm.mul_const C)
  filter_upwards with z
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)

theorem sample_limit (hq : q.b 0 = 1) (hc : Continuous F) (h : ∀ z, ‖F z‖ ≤ C) :
    Tendsto (fun n => sample q n F) atTop (𝓝 (constant * F 0)) := by
  rw [constant,← space_mass q hq,← integral_mul_const]
  simp only [sample,cancel_volume]
  apply tendsto_integral_filter_of_dominated_convergence _ _ _ ((space_int q).norm.mul_const C)
  · filter_upwards with z
    exact tendsto_const_nhds.mul ((hc.tendsto 0).comp (contracted z))
  · exact Eventually.of_forall fun n => ((space_cont q).fun_mul
      (hc.comp (show Continuous (fun z : Space3 => (radius n)⁻¹ • z) by fun_prop))).aestronglyMeasurable
  exact Eventually.of_forall fun n => ae_of_all _ fun z => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)

lemma constant_weight (hm : 0 < m) (k : Space3) :
    constant * ↑(Shell.weight m k) = (2 * ↑(energy m k) : ℂ)⁻¹ := by
  rw [Shell.weight_formula hm,constant,Shell.unitWeight]
  have h : Complex.ofReal ((2*Real.pi)^3) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [Complex.ofReal_div,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_ofNat,
    ← mul_div_assoc,div_eq_mul_inv]
  exact congrArg (fun z => z * (2 * ↑(energy m k) : ℂ)⁻¹) (mul_inv_cancel₀ h) |>.trans (one_mul _)

lemma weight_le (hm : 0 < m) (k : Space3) :
    ‖(Shell.weight m k : ℂ)‖ ≤ Shell.unitWeight / (2*m) := by
  rw [Complex.norm_real,Real.norm_of_nonneg (Shell.weight_pos hm _).le,Shell.weight_formula hm]
  exact div_le_div_of_nonneg_left Shell.unit_pos.le (mul_pos two_pos hm)
    (mul_le_mul_of_nonneg_left (FreeScalar.energy_floor m k) zero_le_two)

end SpinGap.Pilot.Normalization
