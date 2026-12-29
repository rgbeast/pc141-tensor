module

public import ChargeMomentum
public import PilotZeroGap

@[expose] public section

/-! Momentum bookkeeping for a real-time commutator at an arbitrary
slot of a finite word. The coordinates of a gap are the momenta of the
corresponding suffix. Adjacent differences recover field momenta. -/
open MeasureTheory Set Filter Topology Function
open scoped Real
noncomputable section
namespace SpinGap.Pilot.ChargeBoundary
open Profile Tube Lists Wightman.System
open TensorWightman.QFT.Wightman.System (lower)
variable {n : ℕ}

/-- A missing momentum beyond the last event contributes zero. -/
def atIndex (p : Points n) (k : ℕ) : Four := if h : k < n then p ⟨k,h⟩ else 0

lemma at_val (p : Points n) (i : Fin n) : atIndex p i.val = p i :=
  dite_eq_left i.isLt

lemma sums_tail (p : Points (n+1)) (k : ℕ) :
    atIndex (sums p) (k+1) = atIndex (sums (Fin.tail p)) k := by
  by_cases h : k < n
  · rw [atIndex,dite_eq_left (Nat.succ_lt_succ h),atIndex,dite_eq_left h]
    exact sums_succ p ⟨k,h⟩
  · simp [atIndex,h]

lemma adjacent (p : Points n) (i : Fin n) :
    sums p i - atIndex (sums p) (i.val+1) = p i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      rw [Fin.val_zero,sums_tail,sums_zero,Fin.sum_univ_succ]
      cases n with
      | zero => simp [atIndex]
      | succ m =>
        rw [atIndex,dite_eq_left (Nat.succ_pos _)]
        change p 0 + ∑ k, Fin.tail p k - sums (Fin.tail p) 0 = _
        rw [sums_zero,add_sub_cancel_right]
    | succ j =>
      rw [Fin.val_succ,sums_tail,sums_succ]
      exact ih (Fin.tail p) j

def fieldMom (i : Fin n) : Points n →L[ℝ] Four :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Four) i).comp
    (gaps n).symm.toContinuousLinearMap

lemma field_apply (i : Fin n) (p : Points n) :
    fieldMom i p = p i - atIndex p (i.val+1) := by
  have h := adjacent ((gaps n).symm p) i
  change gaps n ((gaps n).symm p) i - atIndex (gaps n ((gaps n).symm p)) _ = _ at h
  rw [(gaps n).apply_symm_apply] at h
  exact h.symm

def slot (i : Fin n) (before : Bool) := if before then i.castSucc else i.succ

def erase (i : Fin n) (p : Points (n+1)) := (extract i.succ p).1

lemma erase_here (i : Fin n) (p : Points (n+1)) :
    erase i p i = p i.castSucc :=
  congrArg p (Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ)

lemma erase_at (i : Fin n) (p : Points (n+1)) (k : ℕ) :
    atIndex (erase i p) k = atIndex p (if k ≤ i.val then k else k+1) := by
  by_cases h : k ≤ i.val
  · have hk := h.trans_lt i.isLt
    rw [ite_eq_left h,atIndex,dite_eq_left hk,atIndex,dite_eq_left (Nat.lt_succ_of_lt hk)]
    exact congrArg p (Fin.succAbove_of_castSucc_lt i.succ ⟨k,hk⟩
      (show k < i.val+1 from Nat.lt_succ_of_le h))
  rw [ite_eq_right h]
  by_cases hk : k < n
  · rw [atIndex,dite_eq_left hk,atIndex,dite_eq_left (Nat.succ_lt_succ hk)]
    exact congrArg p (Fin.succAbove_of_le_castSucc i.succ ⟨k,hk⟩
      (show i.val+1 ≤ k from Nat.lt_of_not_ge h))
  · simp [atIndex,hk]

lemma erase_outside (i j : Fin n) (h : j ≠ i) (before : Bool) (p : Points (n+1)) :
    fieldMom ((slot i before).succAbove j) p = fieldMom j (erase i p) := by
  rw [field_apply,field_apply,← at_val (erase i p) j,erase_at,erase_at]
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have ha : j.castSucc < slot i before := by
      cases before <;> simp [slot] <;> omega
    rw [Fin.succAbove_of_castSucc_lt _ _ ha,
      ite_eq_left (show j.val ≤ i.val from hlt.le),ite_eq_left (show j.val+1 ≤ i.val from hlt)]
    exact congrArg (· - atIndex p (j.val+1)) (at_val p j.castSucc).symm
  · have ha : slot i before ≤ j.castSucc := by
      cases before <;> simp [slot] <;> omega
    rw [Fin.succAbove_of_le_castSucc _ _ ha,Fin.val_succ,
      ite_eq_right (show ¬j.val ≤ i.val from not_le.mpr hgt),
      ite_eq_right (show ¬j.val+1 ≤ i.val by omega)]
    exact congrArg (· - atIndex p (j.val+1+1)) (at_val p j.succ).symm

lemma neighbor_last (i : Fin n) (p : Points n) :
    neighbor i false (lower n p) = Corr.down (atIndex p (i.val+1)) := by
  by_cases h : i.val+1 < n
  · simp only [neighbor,Bool.false_eq_true,ite_false,next,dite_eq_left h,atIndex]
    rfl
  · simp [neighbor,next,pick,atIndex,h]

lemma stress_momentum (i : Fin n) (before : Bool) (p : Points (n+1)) :
    transfer (offset i before) (sign before) (extract i.succ (lower (n+1) p)) =
      Corr.down (fieldMom (slot i before) p) := by
  have hd : (extract i.succ (lower (n+1) p)).2 = Corr.down (p i.succ) := rfl
  have he : (extract i.succ (lower (n+1) p)).1 = lower n (erase i p) := rfl
  cases before with
  | false =>
    rw [after_momentum,hd,he,neighbor_last,field_apply]
    change _ = Corr.down (p i.succ - atIndex p (i.val+1+1))
    rw [erase_at,ite_eq_right (Nat.not_succ_le_self _),map_sub]
  | true =>
    rw [before_momentum,hd,he,field_apply]
    change Corr.down (erase i p i) - Corr.down (p i.succ) =
      Corr.down (p i.castSucc - atIndex p (i.val+1))
    rw [erase_here,map_sub,show atIndex p (i.val+1) = p i.succ from at_val p i.succ]

lemma first_kept (i : Fin n) (p : Points (n+1)) (j : Fin n) (hj : j.val = 0) :
    erase i p j = p 0 := by
  rw [← at_val (erase i p) j,erase_at,hj,ite_eq_left (Nat.zero_le _)]
  exact at_val p 0

def total (p : Points n) := ∑ j, fieldMom j p

lemma total_first (p : Points (n+1)) : total p = p 0 := by
  change (∑ j, (gaps _).symm p j) = _
  rw [← sums_zero]
  exact congrFun ((gaps _).apply_symm_apply p) 0

lemma total_erase (i : Fin n) (p : Points (n+1)) : total (erase i p) = total p := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => rw [total_first,total_first,first_kept i p 0 rfl]

def replaceTotal (i : Fin n) : Points n →ₗ[ℝ] Points n where
  toFun p j := if j = i then ∑ k, p k else p j
  map_add' := by
    intro p q
    funext j
    by_cases h : j = i <;> simp [h,Finset.sum_add_distrib]
  map_smul' := by
    intro r p
    funext j
    by_cases h : j = i <;> simp [h,Finset.smul_sum]

lemma replace_inj (i : Fin n) : Injective (replaceTotal i) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  have hz (j : Fin n) (h : j ≠ i) : p j = 0 := by
    simpa [replaceTotal,h] using! congrFun hp j
  have ht : (∑ j, p j) = 0 := by simpa [replaceTotal] using! congrFun hp i
  rw [Finset.sum_eq_single i (fun j _ => hz j) (by simp)] at ht
  funext j
  by_cases he : j = i
  · subst j
    exact ht
  · exact hz j he

/-- At the distinguished slot retain the total momentum instead of
the field momentum. This is still a linear coordinate system. -/
def coordinates (i : Fin n) : Points n ≃L[ℝ] Points n :=
  (gaps n).symm.trans (LinearEquiv.ofBijective (replaceTotal i)
    ⟨replace_inj i,LinearMap.injective_iff_surjective.mp (replace_inj i)⟩).toContinuousLinearEquiv

lemma coordinates_apply (i j : Fin n) (p : Points n) :
    coordinates i p j = if j = i then total p else fieldMom j p := rfl

def frame (i : Fin n) (g : Fin n → Modulation.Test) : RawTest n :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (coordinates i) (Lists.simple g)

lemma frame_zero (i : Fin n) (W : Dist n) (h : ∀ g, W (frame i g) = 0) : W = 0 := by
  let U := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (F := ℂ) (coordinates i)
  let V := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (F := ℂ) (coordinates i).symm
  have h0 := simple_zero (W.comp U) h
  ext f
  have e : U (V f) = f :=
    SchwartzMap.ext fun p => congrArg f ((coordinates i).symm_apply_apply p)
  rw [← e]
  exact congrArg (fun w : Dist n => w (V f)) h0

end SpinGap.Pilot.ChargeBoundary
