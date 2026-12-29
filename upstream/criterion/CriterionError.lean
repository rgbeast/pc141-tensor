module

public import CriterionBound

@[expose] public section

/-! The error bound counts every queried vacuum value once. A finite
error can disprove an exact zero. The converse requires a limit. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Criterion
open Profile Last Last.Bochner
open Reeh
open Flux (Ix)
variable {L : Type} {J : Finset L} {δ : ℝ}

theorem error_bound {x y : Index J → ℂ} (h : ∀ i, ‖x i - y i‖ ≤ δ) :
    ‖evaluate x - evaluate y‖ ≤ (132 + 9 * (J.card : ℝ)) * δ := by
  have h₁ := bound_sum fun i : Ix => bound_sum fun j : Ix =>
    square_bound (m := fun k l => x (.inl (i,j,k,l))) (n := fun k l => y (.inl (i,j,k,l)))
      sym_norm fun _ _ => h _
  have h₂ := bound_sum fun j : Ix =>
    square_bound (m := fun k l => x (.inr (.inl (j,k,l))))
      (n := fun k l => y (.inr (.inl (j,k,l)))) div_norm fun _ _ => h _
  have h₃ := bound_sum fun B : ↥J =>
    square_bound (m := fun k l => x (.inr (.inr (.inl (B,k,l)))))
      (n := fun k l => y (.inr (.inr (.inl (B,k,l))))) charge_norm fun _ _ => h _
  have h₄ := probe_bound (f := fun k l => x (.inr (.inr (.inr (k,l)))))
    (g := fun k l => y (.inr (.inr (.inr (k,l))))) fun _ _ => h _
  refine (bound_add (bound_add (bound_add h₁ h₂) h₃) h₄).trans_eq ?_
  simp only [Ix,Fintype.card_fin,Fintype.card_coe]
  push_cast
  ring

theorem continuous_evaluate (J : Finset L) :
    Continuous (evaluate (J := J)) := by
  unfold evaluate squareValue
  fun_prop

theorem rejects {x y : Index J → ℂ} (h : ∀ i, ‖x i - y i‖ ≤ δ)
    (ht : (132 + 9 * (J.card : ℝ)) * δ < ‖evaluate x‖) : evaluate y ≠ 0 := by
  intro hy
  have hb := error_bound h
  rw [hy,sub_zero] at hb
  exact (not_le.mpr ht) hb

end SpinGap.Pilot.Criterion
