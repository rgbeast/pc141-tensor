module

public import ShellMeasure

@[expose] public section

/-! Rapid decrease without derivative bounds. These estimates are
stable under integration in any subset of the momentum variables. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Shell
open Profile Last Last.Bochner
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedAddCommGroup Z] {f g : X → ℂ}

def size (x : X) := 1 + ‖x‖
lemma size_pos (x : X) : 0 < size x := by unfold size; positivity
lemma one_size (x : X) : 1 ≤ size x := le_add_of_nonneg_right (norm_nonneg _)
lemma norm_size (x : X) : ‖x‖ ≤ size x := le_add_of_nonneg_left zero_le_one
lemma size_cont : Continuous (size (X := X)) := continuous_const.add continuous_norm
lemma size_fst (z : X × Y) : size z.1 ≤ size z := add_le_add_right (norm_fst_le z) _
lemma size_snd (z : X × Y) : size z.2 ≤ size z := add_le_add_right (norm_snd_le z) _
lemma size_prod (x : X) (y : Y) : size (x,y) ≤ size x * size y := by
  have h : size (x,y) = max (size x) (size y) := by
    simp only [size,Prod.norm_def]
    rcases le_total ‖x‖ ‖y‖ with e|e
    · rw [max_eq_right e,max_eq_right (add_le_add_right e _)]
    · rw [max_eq_left e,max_eq_left (add_le_add_right e _)]
  rw [h]
  exact max_le (le_mul_of_one_le_right (size_pos x).le (one_size y))
    (le_mul_of_one_le_left (size_pos y).le (one_size x))

section
variable [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]

omit [BorelSpace X] in
lemma inv_int (μ : Measure X) [μ.HasTemperateGrowth] :
    Integrable (fun x => (size x ^ μ.integrablePower)⁻¹) μ := by
  have he : ∀ x : X, (1 + ‖x‖) ^ (-(μ.integrablePower : ℝ)) =
      (size x ^ μ.integrablePower)⁻¹ := fun x => by
    rw [Real.rpow_neg (by positivity),Real.rpow_natCast]
    rfl
  simpa only [he] using! Measure.integrable_pow_neg_integrablePower μ

theorem prod_growth (μ : Measure X) (ν : Measure Y) [μ.HasTemperateGrowth]
    [ν.HasTemperateGrowth] [SFinite ν] [SecondCountableTopology Y] :
    (μ.prod ν).HasTemperateGrowth := by
  let n := μ.integrablePower
  let k := ν.integrablePower
  refine ⟨⟨n+k,?_⟩⟩
  have he : (fun x : X × Y => (1 + ‖x‖) ^ (-(↑(n+k) : ℝ))) =
      fun x => (size x ^ (n+k))⁻¹ := by
    funext x
    rw [Real.rpow_neg (by positivity),Real.rpow_natCast]
    rfl
  rw [he]
  apply ((inv_int μ).mul_prod (inv_int ν)).mono'
    ((size_cont.pow _).inv₀ (fun z => (pow_pos (size_pos z) _).ne')).aestronglyMeasurable
  filter_upwards with z
  change ‖(size z ^ (n+k))⁻¹‖ ≤ (size z.1 ^ n)⁻¹ * (size z.2 ^ k)⁻¹
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (pow_pos (size_pos z) _).le),← mul_inv,pow_add]
  rw [← one_div,← one_div]
  apply one_div_le_one_div_of_le (by have := size_pos z.1; have := size_pos z.2; positivity)
  exact mul_le_mul (pow_le_pow_left₀ (size_pos z.1).le (size_fst z) _)
    (pow_le_pow_left₀ (size_pos z.2).le (size_snd z) _)
    (pow_pos (size_pos _) _).le (pow_pos (size_pos _) _).le

instance shell_pair_growth (m : ℝ) : ((shell m).prod (shell m)).HasTemperateGrowth :=
  prod_growth _ _

end

structure Rapid (f : X → ℂ) : Prop where
  cont : Continuous f
  bound : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, size x ^ n * ‖f x‖ ≤ C

namespace Rapid
variable (hf : Rapid f)
include hf

lemma bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C := by simpa using! hf.bound 0

lemma integrable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure X) [μ.HasTemperateGrowth] : Integrable f μ := by
  obtain ⟨C,_,h⟩ := hf.bound μ.integrablePower
  apply ((inv_int μ).const_mul C).mono' hf.cont.aestronglyMeasurable
  filter_upwards with x
  rw [← div_eq_mul_inv,le_div_iff₀ (pow_pos (size_pos x) _),mul_comm]
  exact h x

lemma conjugate : Rapid (fun x => conj (f x)) := by
  refine ⟨hf.cont.star,fun n => ?_⟩
  simpa only [RCLike.norm_conj] using! hf.bound n

lemma mul_bounded (hg : Continuous g) {B : ℝ} (hb : ∀ x, ‖g x‖ ≤ B) :
    Rapid (fun x => f x * g x) := by
  refine ⟨hf.cont.mul hg,fun n => ?_⟩
  obtain ⟨C,hC,h⟩ := hf.bound n
  exact ⟨C*B,mul_nonneg hC ((norm_nonneg _).trans (hb 0)),fun x => by
    rw [norm_mul,← mul_assoc]
    exact mul_le_mul (h x) (hb x) (norm_nonneg _) hC⟩

lemma mul (hg : Rapid g) : Rapid (fun x => f x * g x) := by
  obtain ⟨_,_,hb⟩ := hg.bounded
  exact hf.mul_bounded hg.cont hb

lemma sub (hg : Rapid g) : Rapid (fun x => f x - g x) := by
  refine ⟨hf.cont.sub hg.cont,fun n => ?_⟩
  obtain ⟨C,hC,h⟩ := hf.bound n
  obtain ⟨D,hD,d⟩ := hg.bound n
  refine ⟨C+D,add_nonneg hC hD,fun x => ?_⟩
  apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_pos (size_pos x) n).le).trans
  rw [mul_add]
  exact add_le_add (h x) (d x)

end Rapid

end SpinGap.Pilot.Shell
