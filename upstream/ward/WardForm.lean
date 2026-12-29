module

public import ChargeRim
public import ChargeVertical
public import MultiSteps

@[expose] public section

/-! The Fourier exponent of a stress insertion on the imaginary axis.
Both orders use the same index for the new short gap. -/
open MeasureTheory Set Filter Topology Function
open scoped Real InnerProductSpace
noncomputable section
namespace SpinGap.Pilot.ChargeBoundary
open Profile Tube
variable {n : ℕ}

def spike (k : Option (Fin n)) (v : Four) : Points n :=
  fun j => if k = some j then v else 0

def shiftGap (i : Fin n) (v : Four) := spike (some i) v - spike (next i) v

lemma spike_time (k : Option (Fin n)) : spike k Multi.unitTime = impulse k := by
  funext j
  simp only [spike,impulse,Multi.unitTime]
  split <;> rfl

lemma shiftGap_time (i : Fin n) : shiftGap i Multi.unitTime = direction i := by
  rw [shiftGap,spike_time,spike_time,direction]

lemma spike_form (k : Option (Fin n)) (v : Four) (p : Points n) :
    Cone.exponent n (spike k v) p =
      -↑(v.1 * (pick k p 0).1) + ↑(Pairing.dot v.2 (pick k p 0).2) * Complex.I := by
  cases k with
  | none =>
    have he : spike (n := n) none v = 0 := by funext j; simp [spike]
    simp [he,pick,Pairing.dot]
  | some i =>
    have ht : Cone.temporal (spike (some i) v) p = v.1 * (p i).1 := by
      change (∑ j, (spike (some i) v j).1 * (p j).1) = _
      rw [Finset.sum_eq_single i]
      · simp [spike]
      · intro j _ hj
        simp [spike,Ne.symm hj]
      · simp
    have hs : Cone.positional (spike (some i) v) p = Pairing.dot v.2 (p i).2 := by
      change (∑ j, Pairing.dot (spike (some i) v j).2 (p j).2) = _
      rw [Finset.sum_eq_single i]
      · simp [spike]
      · intro j _ hj
        simp [spike,Ne.symm hj,Pairing.dot]
      · simp
    rw [← Complex.re_add_im (Cone.exponent _ _ _),Cone.exponent_re,Cone.exponent_im,ht,hs,
      Complex.ofReal_neg]
    rfl

lemma pick_after (i : Fin n) (p : Points n) :
    pick (next i) p 0 = atIndex p (i.val+1) := by
  by_cases h : i.val+1 < n
  · simp only [next,dite_eq_left h,atIndex]
    rfl
  · simp [next,pick,atIndex,h]

lemma shift_form (i : Fin n) (v : Four) (p : Points n) :
    Cone.exponent n (shiftGap i v) p =
      -↑(v.1 * (fieldMom i p).1) + ↑(Pairing.dot v.2 (fieldMom i p).2) * Complex.I := by
  rw [shiftGap,map_sub,sub_apply,spike_form,spike_form,pick_after,field_apply]
  have he : pick (some i) p 0 = p i := rfl
  rw [he]
  simp [Pairing.dot]
  ring

lemma put_zero_form (i : Fin n) (y : Points n) (p : Points (n+1)) :
    Cone.exponent (n+1) (put i false 0 y) p = Cone.exponent n y (erase i p) := by
  apply Complex.ext
  · rw [Cone.exponent_re,Cone.exponent_re,neg_inj]
    change (∑ j, (put i false 0 y j).1 * (p j).1) = _
    rw [Fin.sum_univ_succAbove _ (slot i false),put_here]
    simp only [put_other,Prod.fst_zero,zero_mul,zero_add]
    rfl
  · rw [Cone.exponent_im,Cone.exponent_im]
    change (∑ j, Pairing.dot (put i false 0 y j).2 (p j).2) = _
    rw [Fin.sum_univ_succAbove _ (slot i false),put_here]
    simp only [put_other,Prod.snd_zero,show ∀ z, Pairing.dot 0 z = 0 by simp [Pairing.dot],zero_add]
    rfl

open Tensor Pairing

lemma transfer_field (i : Fin n) (o : Bool) (p : Points (n+1)) :
    transfer (offset i o) (sign o) (extract i.succ p) 0 = fieldMom (slot i o) p := by
  cases o
  · rw [after_momentum,Pi.sub_apply,field_apply]
    change p i.succ - pick (next i) (erase i p) 0 = p i.succ - atIndex p (i.val+1+1)
    rw [pick_after,erase_at,ite_eq_right (Nat.not_succ_le_self _)]
  · rw [before_momentum,Pi.sub_apply,field_apply]
    change erase i p i - p i.succ = p i.castSucc - atIndex p (i.val+1)
    rw [erase_here,show atIndex p (i.val+1) = p i.succ from at_val p i.succ]

lemma thermal_axis (i : Fin n) (o : Bool) (z : Points n × P1) (t : ℝ) :
    (↑(depth o (axisTime t)) : ℂ) * (↑(neighbor i o z.1 0).1 - ↑(z.2 0).1) =
      -↑(t * (transfer (offset i o) (sign o) z 0).1) := by
  cases o
  · rw [after_momentum,depth,axis_im]
    simp
    ring
  · rw [before_momentum,depth,axis_im]
    simp

def splitGap (i : Fin n) (o : Bool) (y : Points n) (v : Four) :=
  put i false 0 y + shiftGap (slot i o) v

/-- Equality of the actual test exponents on all momenta, including
off the vacuum slice. There is no restriction on the real arguments. -/
theorem imaginary_form (i : Fin n) (o : Bool) (y : Points n) (t : ℝ) (x : Space3) :
    atSpace i o y (axisTime t) x = Cone.exponent _ (splitGap i o y (t,x)) := by
  ext1 p
  have hz : (axisTime t).re = 0 := by simp [axisTime]
  have he : (extract i.succ).toContinuousLinearMap p = extract i.succ p := rfl
  simp only [he,atSpace,full,short,ContinuousLinearMap.comp_apply,add_apply,
    thermal,thermal_axis,wave_apply,real_wave,hz,zero_mul,zero_add,splitGap,map_add,
    put_zero_form,shift_form,transfer_field,add_assoc]
  rfl

theorem density_value (W : Dist (n+1)) (i : Fin n) (o : Bool) (y : Points n)
    (t : ℝ) (x : Space3) :
    densityAt W i o y (axisTime t) x = value W (splitGap i o y (t,x)) := by
  rw [densityAt,imaginary_form]
  rfl

end SpinGap.Pilot.ChargeBoundary
