module

public import FockPair

@[expose] public section

/-! The double factorial cancellation is independent of the symmetry
of the vertex in its two arguments. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Fock
open Profile Last Last.Bochner
open Shell
variable {n : ℕ} {u v : State} {A B : Kernel} {m : ℝ}

variable {a b : Space3 → ℂ} {K L : FreeScalar.Pair → ℂ}

lemma part_pair (m : ℝ) (n : ℕ) (h : Rapid K) (hu : Good u) (hv : Good v) :
    part m u (createPair K v) (n+2) = part m (destroyPair m (starPair K) u) v n := by
  rw [createPair,destroyPair,part_emit m (n+1) hu (pair_fast h hv.quick),
    part_absorb_left m n (pair_in_fast m (show Growth (starPair K) from h.conjugate.growth) hu.quick) hv.quick]
  exact integral_congr_ae (ae_of_all _ fun k => part_create m n (row_rapid h k) (hu.head k) hv)

theorem adjoint_pair (m : ℝ) (h : Rapid K) (hu : Good u) (hv : Good v) :
    bracket m u (createPair K v) = bracket m (destroyPair m (starPair K) u) v := by
  rw [shift_sum m hu _ (show createPair K v [] = 0 from rfl)]
  have hsum := (summable_nat_add_iff 1).mpr (bracket_series m hu.short (createPair K v))
  have he : part m u (createPair K v) (0+1) = 0 := by
    rw [← part_hermitian]
    have hh : part m (createPair K v) u (0+1) = 0 := by
      apply part_null
      intro l hl
      cases l with
      | nil => simp at hl
      | cons k l =>
        have : l = [] := List.eq_nil_of_length_eq_zero (by simpa using! hl)
        rw [this]
        simp [createPair,create,emit_cons]
    rw [hh,map_zero]
  rw [hsum.tsum_eq_zero_add,he,zero_add]
  exact tsum_congr (fun n => part_pair m n h hu hv)

theorem adjoint_pair_in (m : ℝ) (h : Rapid K) (hu : Good u) (hv : Good v) :
    bracket m u (destroyPair m K v) = bracket m (createPair (starPair K) u) v := by
  have ha : Rapid (starPair K) := h.conjugate
  rw [← bracket_hermitian,← bracket_hermitian m v (createPair _ _),adjoint_pair m ha hv hu]
  have he : starPair (starPair K) = K := by ext x; simp [starPair]
  rw [he]

end SpinGap.Pilot.Fock
