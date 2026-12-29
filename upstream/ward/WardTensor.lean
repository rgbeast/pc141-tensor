module

public import WardOrder
public import MultiConservation

@[expose] public section

/-! Linearity at the stress slot and the two Wick phases. A modified
time polarization supplies the unrotated spatial current at the rim. -/
open MeasureTheory Set Filter Topology Function
open scoped Real InnerProductSpace
noncomputable section
namespace SpinGap.Pilot.ChargeBoundary
open TensorWightman.QFT.Wightman.Multiplet (label wick_weight multiplier)
open TensorWightman.QFT.Wightman.System renaming flip → flipTest, flip_flip → flipTest_involutive
open Profile Tube
variable {n : ℕ}
open Wightman
open Fields (Args)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {d : Last.Data E} {F : System d L}
    {Tag : Type} {r : Tag → ℕ} {M : Multiplet F r} {A : StressTensor F}

open Multi
open Flux (Ix)

lemma letters_scale (F : System d L) (u : Fin n → L) (f : Fin n → Corr.SpaceTest)
    (i : Fin n) (a : L) (c : ℂ) :
    F.letters (update u i (c • a)) f = c • F.letters (update u i a) f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp only [F.cons,update_self,Fin.tail_update_zero,_root_.map_smul,LinearMap.smul_apply]
    | succ i =>
      simp only [F.cons,Fin.tail_update_succ,update_of_ne (Fin.succ_ne_zero i).symm,ih,
        _root_.map_smul]

open Lists in
lemma scalar_scale (F : System d L) (u : Fin n → L) (i : Fin n)
    (a : L) (c : ℂ) (f : RawTest n) :
    F.scalar (update u i (c • a)) f = c * F.scalar (update u i a) f := by
  let D := F.scalar (update u i (c • a)) - c • F.scalar (update u i a)
  have hz : (D.comp (flipTest _)).comp (push _) = 0 := by
    apply simple_zero
    intro g
    change D (flipTest _ (elementary g)) = 0
    simp only [D,sub_apply,smul_apply,scalar_eq,flipTest_involutive,
      expected_matrix,matrix,letters_scale,Submodule.coe_smul_of_tower,inner_smul_right,
      smul_eq_mul,sub_self]
  exact sub_eq_zero.mp (from_flipped D hz f)

lemma scale_density (F : System d L) (u : Fin n → L) (i : Fin n) (o : Bool)
    (a : L) (c : ℂ) (y : Points n) (z : ℂ) (x : Space3) :
    densityAt (F.scalar (put i o (c • a) u)) i o y z x =
      c * densityAt (F.scalar (put i o a u)) i o y z x := by
  have h := scalar_scale F (put i o a u) (slot i o) a c
  simp only [put_update] at h
  exact h _

def rawMixed (k : Fin 3) : Args Stress.rank :=
  ⟨(),![Null.V (Null.U k.succ),(-Complex.I) • Null.V (Null.U 0)]⟩

lemma mixed_weight (k : Fin 3) (p : Null.Choices) :
    Fields.weight (rawMixed k) p = (-Complex.I) * Fields.weight (stressArg k.succ 0) p := by
  change (∏ j : Fin 2, ![Null.V (Null.U k.succ),(-Complex.I) • Null.V (Null.U 0)] j (p j)) =
    _ * ∏ j : Fin 2, ![Null.V (Null.U k.succ),Null.V (Null.U 0)] j (p j)
  rw [Fin.prod_univ_two,Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Pi.smul_apply,smul_eq_mul]
  ring

lemma rawMixed_label (J : M.Contains A) (k : Fin 3) :
    M.label (J.put (rawMixed k)) = A.T k.succ 0 := by
  rw [J.agrees]
  have he : A.multiplet.label (rawMixed k) =
      (-Complex.I) • A.multiplet.label (stressArg k.succ 0) := by
    rw [label,label,contract,contract,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro p _
    erw [wick_weight,wick_weight,mixed_weight,smul_smul,mul_left_comm]
  rw [he,A.component_label,smul_smul]
  simp [multiplier,Fin.succ_ne_zero,Complex.I_mul_I]

def wickFactor (j : Ix) := multiplier j * multiplier 0

lemma wick_zero : wickFactor 0 = -1 := by
  simp [wickFactor,multiplier,Complex.I_mul_I]

lemma wick_space (k : Fin 3) : wickFactor k.succ = Complex.I := by
  simp [wickFactor,multiplier,Fin.succ_ne_zero]

/-- All four Euclidean components in one formula. -/
theorem component_axis (J : M.Contains A) (hw : F.Fixed) (u : Fin n → Args r) (i : Fin n)
    {a : Four} {q : Points n} {t : ℝ} (hn : t ≠ 0) (ht : ∀ j, |t| < (gaps a q j).1)
    (x : Space3) (j : Ix) :
    J.component (pack u q) j 0 (q i + (t,x)) =
      wickFactor j * densityAt (inserted A (M.label ∘ u) i (orderAt t) j)
        i (orderAt t) (gaps a q) (axisTime t) x := by
  have he := density_evaluate M hw u (J.put (stressArg j 0)) i hn ht x
  rw [J.agrees,A.component_label,scale_density] at he
  exact he.symm

end SpinGap.Pilot.ChargeBoundary
