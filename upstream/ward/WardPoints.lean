module

public import WardForm

@[expose] public section

/-! Duplicating an event and shifting only the stress slot. The first
gap remains free and receives the shift if the insertion is first. -/
open MeasureTheory Set Filter Topology Function
open scoped Real InnerProductSpace
noncomputable section
namespace SpinGap.Pilot.ChargeBoundary
open Profile Tube
variable {n : ℕ}

open Multi (gaps delta)

lemma put_cast {X : Type} (i j : Fin n) (o : Bool) (x : X) (a : Fin n → X)
    (h : j.castSucc < slot i o) : put i o x a j.castSucc = a j := by
  rw [← Fin.succAbove_of_castSucc_lt _ _ h,put_other]

lemma put_above {X : Type} (i j : Fin n) (o : Bool) (x : X) (a : Fin n → X)
    (h : slot i o ≤ j.castSucc) : put i o x a j.succ = a j := by
  rw [← Fin.succAbove_of_le_castSucc _ _ h,put_other]

lemma dup_cast {X : Type} (i j : Fin n) (o : Bool) (a : Fin n → X) (h : j ≤ i) :
    put i o (a i) a j.castSucc = a j := by
  cases o
  · exact put_cast _ _ _ _ _ (show j.val < i.val+1 by omega)
  rcases h.eq_or_lt with rfl|hl
  · exact put_here _ true _ _
  exact put_cast _ _ _ _ _ hl

lemma dup_succ {X : Type} (i j : Fin n) (o : Bool) (a : Fin n → X) (h : i ≤ j) :
    put i o (a i) a j.succ = a j := by
  cases o
  · rcases h.eq_or_lt with rfl|hl
    · exact put_here _ false _ _
    exact put_above _ _ _ _ _ (show i.val+1 ≤ j.val from hl)
  exact put_above _ _ _ _ _ h

lemma dup_gaps (i : Fin n) (o : Bool) (a : Four) (q : Points n) :
    gaps a (put i o (q i) q) = put i false 0 (gaps a q) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    funext j
    cases j using Fin.cases with
    | zero =>
      rw [Multi.gaps_zero]
      exact ((put_cast i 0 false 0 (gaps a q)
        (show 0 < i.val+1 from Nat.succ_pos _)).trans (Multi.gaps_zero _ _)).symm
    | succ j =>
      rw [Multi.gaps_succ]
      rcases lt_trichotomy j i with hl|heq|hr
      · obtain ⟨k,hk⟩ : ∃ k : Fin n, k.castSucc = j :=
          ⟨⟨j.val,by omega⟩,Fin.ext rfl⟩
        subst j
        have hki : k.succ ≤ i := hl
        rw [Fin.succ_castSucc,dup_cast i _ o q hki,dup_cast i _ o q hl.le,
          put_cast i k.succ false _ _ (Nat.lt_succ_of_le hki),Multi.gaps_succ]
      · subst j
        rw [dup_succ i _ o q le_rfl,dup_cast i _ o q le_rfl,sub_self]
        exact (put_here i false _ _).symm
      · obtain ⟨k,hk⟩ : ∃ k : Fin n, k.succ = j :=
          ⟨⟨j.val-1,by omega⟩,Fin.ext (by simp; omega)⟩
        subst j
        have hki : i ≤ k.castSucc := Nat.le_of_lt_succ hr
        rw [← Fin.succ_castSucc,dup_succ i _ o q hr.le,dup_succ i _ o q hki,
          put_above i k.succ false _ _ hr,Multi.gaps_succ]

lemma next_some (i j : Fin n) : next i = some j ↔ i.val+1 = j.val := by
  by_cases h : i.val+1 < n
  · rw [next,dite_eq_left h,Option.some.injEq,Fin.ext_iff]
  · rw [next,dite_eq_right h]
    exact iff_of_false (by simp) (fun he => h (he.symm ▸ j.isLt))

lemma delta_spike (i : Fin n) (v : Four) :
    delta n (spike (some i) v) = shiftGap i v := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [Multi.delta_first]
    funext j
    cases j using Fin.cases with
    | zero => simp [Multi.gaps_zero,shiftGap,spike,next_some]
    | succ j =>
      rw [Multi.gaps_succ,shiftGap,Pi.sub_apply]
      simp only [spike,next_some,Option.some.injEq,Fin.val_succ,Fin.ext_iff,Fin.val_castSucc,
        Nat.add_right_cancel_iff]

def expanded (i : Fin n) (o : Bool) (q : Points n) (v : Four) :=
  put i o (q i + v) q

lemma expanded_add (i : Fin n) (o : Bool) (q : Points n) (v : Four) :
    expanded i o q v = put i o (q i) q + spike (some (slot i o)) v := by
  funext j
  by_cases hj : j = slot i o
  · subst j
    simp [expanded,put_here,spike]
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
  rw [expanded,put_other,Pi.add_apply,put_other]
  simp [spike,Ne.symm (Fin.succAbove_ne _ _)]

theorem expanded_gaps (i : Fin n) (o : Bool) (a : Four) (q : Points n) (v : Four) :
    splitGap i o (gaps a q) v =
      gaps (a + spike (some (slot i o)) v 0) (expanded i o q v) := by
  rw [splitGap,← dup_gaps i o,← delta_spike,Multi.delta_first,expanded_add]
  funext j
  cases j using Fin.cases <;> simp only [Multi.gaps_zero,Multi.gaps_succ,Pi.add_apply]
  abel

end SpinGap.Pilot.ChargeBoundary
