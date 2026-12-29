module

public import NormalizationSpace

@[expose] public section

/-! Expanding a plateau preserves the local window. Its Fourier factor
has a reciprocal dilation with the exact opposite volume Jacobian. -/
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

def radius (n : ℕ) : ℝ := (n:ℝ) + 1

lemma radius_one (n : ℕ) : 1 ≤ radius n := le_add_of_nonneg_left (Nat.cast_nonneg _)
lemma radius_pos (n : ℕ) : 0 < radius n := zero_lt_one.trans_le (radius_one n)

def expand (q : Window) (n : ℕ) : Window where
  α := q.α
  smooth := q.smooth
  compact := q.compact
  unit := q.unit
  b y := q.b ((radius n)⁻¹ • y)
  regular := q.regular.comp (contDiff_id.const_smul (radius n)⁻¹)
  bounded := q.bounded.comp_smul (inv_ne_zero (radius_pos n).ne')

lemma fits (h : Window.Fits a q) (n : ℕ) : Window.Fits a (expand q n) := by
  refine ⟨h.1,fun y hy => h.2 _ ?_⟩
  have he : Pairing.vec ((radius n)⁻¹ • y) = (radius n)⁻¹ • Pairing.vec y :=
    Pairing.basisChange.symm.map_smul _ _
  rw [he,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (radius_pos n).le)]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((inv_le_one₀ (radius_pos n)).mpr (radius_one n))).trans hy

lemma center (ha : 0 < a) (h : Window.Fits a q) : q.b 0 = 1 := by
  apply h.2
  rw [show Pairing.vec 0 = 0 from map_zero Pairing.basisChange.symm,norm_zero]
  positivity

lemma contracted (z : Space3) : Tendsto (fun n => (radius n)⁻¹ • z) atTop (𝓝 0) := by
  have h : Tendsto (fun n => (radius n)⁻¹) atTop (𝓝 0) := by
    simpa only [radius,one_div] using! (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  simpa using! h.smul (tendsto_const_nhds (x := z))

lemma dual_space (q : Window) (n : ℕ) (z : Space3) :
    space (expand q n) ((radius n)⁻¹ • z) =
      radius n ^ Module.finrank ℝ Space3 • space q z := by
  rw [space,space,← Measure.integral_comp_inv_smul_of_nonneg _ _ (radius_pos n).le]
  apply integral_congr_ae
  filter_upwards with y
  rw [dot_scal,dot_scale']
  rfl

lemma cancel_volume (q : Window) (n : ℕ) (F : Space3 → ℂ) :
    (∫ z, space (expand q n) z * F z ∂dx) =
      ∫ z, space q z * F ((radius n)⁻¹ • z) ∂dx := by
  rw [← smul_right_inj (pow_ne_zero (Module.finrank ℝ Space3) (radius_pos n).ne')]
  rw [← Measure.integral_comp_inv_smul_of_nonneg _ _ (radius_pos n).le,← integral_smul]
  apply integral_congr_ae
  filter_upwards with z
  rw [dual_space,smul_mul_assoc]

end SpinGap.Pilot.Normalization
