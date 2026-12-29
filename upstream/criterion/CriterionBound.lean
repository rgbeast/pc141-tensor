module

public import CriterionArray

@[expose] public section

/-! Uniform perturbation estimates for a quadratic test on a matrix
of vacuum entries. The matrix itself may be arbitrary complex data. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Criterion
open Profile Last Last.Bochner
open Reeh
open Flux (Ix)
variable {L : Type} {J : Finset L} {δ : ℝ}

variable {E I : Type} [NormedAddCommGroup E] [Fintype I]

lemma bound_sum {f g : I → E} (h : ∀ i, ‖f i - g i‖ ≤ δ) :
    ‖∑ i, f i - ∑ i, g i‖ ≤ (Fintype.card I : ℝ) * δ := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)).trans_eq (by simp)

lemma bound_add {a b c d : E} {r s : ℝ} (h : ‖a-c‖ ≤ r) (k : ‖b-d‖ ≤ s) :
    ‖(a+b)-(c+d)‖ ≤ r+s := by
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add h k)

lemma bound_sub {a b c d : E} {r s : ℝ} (h : ‖a-c‖ ≤ r) (k : ‖b-d‖ ≤ s) :
    ‖(a-b)-(c-d)‖ ≤ r+s := by
  rw [sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans (add_le_add h k)

theorem square_bound {c : I → ℂ} {m n : I → I → ℂ}
    (hc : ∀ i, ‖c i‖ = 1) (h : ∀ i j, ‖m i j - n i j‖ ≤ δ) :
    ‖squareValue c m - squareValue c n‖ ≤ (Fintype.card I : ℝ) * (Fintype.card I * δ) := by
  rw [squareValue,squareValue,Real.norm_eq_abs]
  apply (abs_norm_sub_norm_le _ _).trans
  apply bound_sum
  intro i
  rw [← mul_sub,norm_mul,RCLike.norm_conj,hc,one_mul]
  apply bound_sum
  intro j
  rw [← mul_sub,norm_mul,hc,one_mul]
  exact h i j

lemma sym_norm (i : Fin 2) : ‖![(1:ℂ),-1] i‖ = 1 := by
  fin_cases i <;> simp

lemma div_norm (i : Ix) : ‖(Polarization.sign i : ℂ)‖ = 1 := by
  by_cases h : i = 0 <;> simp [Polarization.sign,h]

lemma charge_norm (i : Fin 3) : ‖signs i‖ = 1 := by
  fin_cases i <;> simp [signs,Complex.norm_I]

lemma probe_bound {f g : Fin 2 → Fin 2 → ℂ} (h : ∀ i j, ‖f i j - g i j‖ ≤ δ) :
    ‖((f 0 0 - f 0 1) - (f 1 0 - f 1 1)).re -
      ((g 0 0 - g 0 1) - (g 1 0 - g 1 1)).re‖ ≤ δ+δ+(δ+δ) := by
  rw [Real.norm_eq_abs,← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (bound_sub
    (bound_sub (h 0 0) (h 0 1)) (bound_sub (h 1 0) (h 1 1)))

end SpinGap.Pilot.Criterion
