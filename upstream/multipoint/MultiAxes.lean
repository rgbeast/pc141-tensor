module

public import MultiPlanes

@[expose] public section

/-! The signed permutation for each quantization and the Wick factors of its individual indices. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Multi
open Profile Tube
open Operator
open Flux (Ix)
open Null (U V entry)
open TensorWightman.QFT.Wightman.Multiplet (multiplier)

def exchange (D : Direction) := Equiv.swap (0 : Ix) D.1.succ

def parity (D : Direction) (i : Ix) : ℝ :=
  let z : ℝ := if D.2 then 1 else -1
  if i = 0 then -z else if i = D.1.succ then z else 1

def gamma (D : Direction) (i : Ix) : ℂ :=
  ↑(parity D i) * multiplier (exchange D i)

lemma parity_sq (D : Direction) (i : Ix) : parity D i ^ 2 = 1 := by
  unfold parity
  dsimp
  split_ifs <;> norm_num

lemma gamma_sq (D : Direction) (i : Ix) :
    gamma D i ^ 2 = -(Polarization.sign (exchange D i) : ℂ) := by
  rw [gamma,mul_pow,← Complex.ofReal_pow,parity_sq,Complex.ofReal_one,one_mul]
  by_cases h : exchange D i = 0
  · simp [multiplier,Polarization.sign,h,Complex.I_sq]
  · simp [multiplier,Polarization.sign,h]

lemma quarter_frame (D : Direction) (i : Ix) :
    Corr.quarter (normal D) (U i) = parity D i • U (exchange D i) := by
  rcases D with ⟨j,b⟩
  fin_cases j <;> cases b <;> fin_cases i <;> apply Prod.ext <;>
    simp [Corr.quarter,Pair.rotate_time,Pair.rotate_space,Tensor.longitudinal,
      U,Lie.e,Lie.v,Lie.dir,Pairing.dot,normal,position,parity,exchange,Equiv.swap_apply_def,
      Prod.mk_add_mk,show (2 : Fin 3).succ = 3 by rfl]
  all_goals rfl

lemma turn_vector (a : Axis) (q : Four) :
    Pol.turn a (-(π/2)) (Null.V q) = Null.V (Corr.quarter a q) := by
  have hv (p : Four) : Null.V p = fun j => ↑(entry p j) := rfl
  rw [hv,hv]
  funext k
  fin_cases k <;>
    simp [Pol.turn,Pol.changePlane,Pol.proj,Pol.E0,Pol.E,Null.entry_eq,
      Corr.quarter,Pair.rotate_time,Pair.rotate_space,Tensor.longitudinal,Pairing.dot,Matrix.vecHead,Matrix.vecTail] <;> ring_nf <;> simp

lemma turn_unit (D : Direction) (i : Ix) :
    Pol.turn (normal D) (-(π/2)) (Null.V (U i)) =
    (↑(parity D i) : ℂ) • Null.V (U (exchange D i)) := by
  rw [turn_vector,quarter_frame]
  funext k
  exact (congrArg Complex.ofReal (Null.entry_smul _ _ _)).trans (Complex.ofReal_mul _ _)

def stressArg (i j : Ix) := Null.pair (U i) (U j)

lemma arg_eq (i j : Ix) : stressArg i j = Fields.basis (Stress.label i j) :=
  (Wightman.StressTensor.basis i j).symm

lemma turn_weight (D : Direction) (i j : Ix) (p : Null.Choices) :
    Fields.weight (Corr.toTime (normal D) (stressArg i j)) p =
    ↑(parity D i) * ↑(parity D j) * Fields.weight (stressArg (exchange D i) (exchange D j)) p := by
  change (∏ k : Fin 2, Pol.turn (normal D) (-(π/2)) (![Null.V (U i),Null.V (U j)] k) (p k)) =
    _ * ∏ k : Fin 2, ![Null.V (U (exchange D i)),Null.V (U (exchange D j))] k (p k)
  rw [Fin.prod_univ_two,Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,turn_unit,Pi.smul_apply,smul_eq_mul]
  ring

lemma form_scaled (u : Four) (c : ℝ) (p : Four) :
    Curl.form (c • u) (Corr.down p) = ↑c * Curl.form u (Corr.down p) := by
  change Cone.exponent 1 (Pair.singletonCLM (c • u)) _ = _
  rw [_root_.map_smul,_root_.map_smul,smul_apply,Complex.real_smul]
  rfl

lemma form_index (i : Ix) (p : Four) :
    Curl.form (U i) (Corr.down p) = Complex.I * multiplier i * ↑(KL.lower p i) := by
  cases i using Fin.cases with
  | zero =>
    change Curl.form Lie.e _ = Complex.I * Complex.I * ↑p.1
    rw [Curl.form_e,Complex.I_mul_I,neg_one_mul]
  | succ k =>
    fin_cases k <;> apply Complex.ext <;>
      simp [Curl.form,Cone.exponent_re,Cone.exponent_im,Cone.temporal,Cone.positional,
        Pair.single,Corr.down_apply,U,Lie.v,Lie.dir,Pairing.dot,KL.lower,multiplier]

lemma form_quarter (D : Direction) (i : Ix) (p : Four) :
    Curl.form (Corr.quarter (normal D) (U i)) (Corr.down p) =
      Complex.I * gamma D i * ↑(KL.lower p (exchange D i)) := by
  rw [quarter_frame,form_scaled,form_index,gamma]
  ring

end SpinGap.Pilot.Multi

namespace SpinGap.Pilot.Wightman.StressTensor
open Profile Tube
open Multi
open Fields (Args turn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : Wightman.System d L} {n : ℕ}
    (A : StressTensor W)

open Operator
open Flux (Ix)
open Null (U V entry)
open TensorWightman.QFT.Wightman.Multiplet (label multiplier wick_weight)
open TensorWightman.QFT.Wightman.Multiplet renaming phase → tensorPhase

lemma component_label (i j : Ix) :
    A.multiplet.label (stressArg i j) = (multiplier i * multiplier j) • A.T i j := by
  rw [arg_eq,A.multiplet.label_basis]
  have hp : tensorPhase (Stress.label i j) = multiplier i * multiplier j :=
    Fin.prod_univ_two (fun k : Fin 2 => multiplier (![i,j] k))
  rw [hp]
  rfl

lemma quarter_label (D : Direction) (i j : Ix) :
    A.multiplet.label (Corr.toTime (normal D) (stressArg i j)) =
      (gamma D i * gamma D j) • A.T (exchange D i) (exchange D j) := by
  have he : A.multiplet.label (Corr.toTime (normal D) (stressArg i j)) =
      ((↑(parity D i) : ℂ) * ↑(parity D j)) • A.multiplet.label (stressArg (exchange D i) (exchange D j)) := by
    rw [label,label,contract,contract,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro p _
    erw [wick_weight,wick_weight,turn_weight,smul_smul,mul_left_comm]
  rw [he,A.component_label,smul_smul,gamma,gamma]
  congr 1
  ring

end SpinGap.Pilot.Wightman.StressTensor
