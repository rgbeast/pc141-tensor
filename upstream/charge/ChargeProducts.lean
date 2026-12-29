module

public import ChargeJump
public import ChargePin

@[expose] public section

/-! The real tests at the two ends of the weak limit. The vacuum
sets the total momentum equal to zero. On this slice the independent
product tests have one free slot for the local approximate identity. -/
open MeasureTheory Set Filter Topology Function
open scoped Real InnerProductSpace
noncomputable section
namespace SpinGap.Pilot.ChargeBoundary
open TensorWightman.QFT.Wightman.System renaming flip → flipTest, flip_flip → flipTest_involutive
open Profile Tube Lists Modulation Wightman Wightman.System
open TensorWightman.QFT.Wightman.System (lower)
variable {n : ℕ}

lemma elem_eval (g : Fin n → Test) (p : Points n) :
    elementary g p = ∏ j, g j (fieldMom j p) :=
  simple_eval g ((gaps n).symm p)

lemma frame_eval (i : Fin n) (g : Fin n → Test) (p : Points n) :
    frame i g p = ∏ j, g j (if j = i then total p else fieldMom j p) :=
  simple_eval g (coordinates i p)

lemma replace (i : Fin n) (g : Fin n → Test) (h : Test)
    (p : Points n) (hz : total p = 0) :
    g i 0 * elementary (update g i h) p = h (fieldMom i p) * frame i g p := by
  rw [frame_eval,elem_eval]
  rw [← Finset.mul_prod_erase _ (fun j => (update g i h) j (fieldMom j p))
        (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => g j (if j = i then total p else fieldMom j p))
        (Finset.mem_univ i),update_self,ite_eq_left rfl,hz,mul_left_comm]
  congr 1
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have hji := (Finset.mem_erase.mp hj).1
  rw [update_of_ne hji,ite_eq_right hji]

def put {X : Type} (i : Fin n) (before : Bool) (x : X) (g : Fin n → X) : Fin (n+1) → X :=
  Fin.insertNth (α := fun _ => X) (slot i before) x g

lemma put_here {X : Type} (i : Fin n) (before : Bool) (x : X) (g : Fin n → X) :
    put i before x g (slot i before) = x :=
  Fin.insertNth_apply_same (α := fun _ => X) (slot i before) x g

lemma put_other {X : Type} (i : Fin n) (before : Bool) (x : X) (g : Fin n → X)
    (j : Fin n) : put i before x g ((slot i before).succAbove j) = g j :=
  Fin.insertNth_apply_succAbove (α := fun _ => X) (slot i before) x g j

lemma put_center (i : Fin n) (before : Bool) :
    (slot i before).succAbove i = slot i (!before) := by
  cases before
  · exact Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ
  · exact Fin.succAbove_of_le_castSucc _ _ le_rfl

lemma insert_product (i : Fin n) (before : Bool) (g : Fin n → Test)
    (h b : Test) (p : Points (n+1)) (hz : total p = 0) :
    g i 0 * elementary (put i before b (update g i h)) p =
      h (fieldMom (slot i (!before)) p) * (b (fieldMom (slot i before) p) *
        frame i g (erase i p)) := by
  let a := slot i before
  let k := put i before b (update g i h)
  rw [elem_eval,Fin.prod_univ_succAbove _ (slot i before),put_here]
  have hprod : (∏ j, k (a.succAbove j) (fieldMom (a.succAbove j) p)) =
      h (fieldMom (slot i (!before)) p) *
        ∏ j ∈ Finset.univ.erase i, g j (fieldMom j (erase i p)) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    dsimp only [k,a]
    rw [put_other,update_self,put_center]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    rw [put_other,update_of_ne hji,erase_outside i j hji]
  have hframe : frame i g (erase i p) =
      g i 0 * ∏ j ∈ Finset.univ.erase i, g j (fieldMom j (erase i p)) := by
    rw [frame_eval,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ite_eq_left rfl,total_erase,hz]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [ite_eq_right (Finset.mem_erase.mp hj).1]
  rw [hprod,hframe]
  ring

lemma limit_flip (i : Fin n) (before : Bool) (φ : Corr.SpaceTest)
    (f : RawTest n) (p : Points (n+1)) :
    flipTest _ (limitTest i before φ (flipTest _ f)) p =
      Corr.forward φ (fieldMom (slot i before) p) * f (erase i p) := by
  change test (offset i before) (sign before) (flipTest _ f) (Tensor.transform false φ)
    (extract i.succ (lower _ p)) = _
  rw [test_apply,stress_momentum,mul_comm]
  have he : (extract i.succ (lower _ p)).1 = lower n (erase i p) := rfl
  rw [he]
  change Corr.forward φ (fieldMom (slot i before) p) *
    (flipTest n (flipTest n f)) (erase i p) = _
  rw [flipTest_involutive]

def productTests (i : Fin n) (before : Bool) (φ ψ : Corr.SpaceTest) (g : Fin n → Test) :=
  put i before (Corr.forward φ) (update g i (Corr.forward ψ))

lemma charge_product (i : Fin n) (before : Bool) (φ ψ : Corr.SpaceTest)
    (g : Fin n → Test) (p : Points (n+1)) (hz : total p = 0) :
    g i 0 * elementary (productTests i before φ ψ g) p =
      multiply (slot i (!before)) ψ
        (flipTest _ (limitTest i before φ (flipTest _ (frame i g)))) p := by
  rw [multiply_apply,limit_flip]
  exact insert_product i before g _ _ p hz

lemma time_flip (i : Fin n) (p : Points n) :
    realTime i (lower n p) = Complex.I * ↑(fieldMom i p).1 := by
  rw [real_apply,neighbor_last,Corr.down_apply,field_apply,Prod.fst_sub,Complex.ofReal_sub]
  rfl

lemma derivative_forward (ψ : Corr.SpaceTest) (p : Four) :
    Corr.forward (-(Wightman.derivative 0 ψ)) p = Complex.I * ↑p.1 * Corr.forward ψ p := by
  have h := momentum_derivative 0 (Corr.forward ψ)
  rw [Corr.right] at h
  rw [h,← neg_smul,neg_neg,_root_.map_smul,Corr.left,
    smul_apply,smul_eq_mul,Source.times_apply]
  change Complex.I * (Corr.forward ψ p * (↑p.1 : ℂ)) = _
  ring

def velocity (i : Fin n) (ψ : Corr.SpaceTest) (g : Fin n → Test) :=
  update g i (Corr.forward (-(Wightman.derivative 0 ψ)))

lemma velocity_product (i : Fin n) (ψ : Corr.SpaceTest)
    (g : Fin n → Test) (p : Points n) (hz : total p = 0) :
    g i 0 * elementary (velocity i ψ g) p =
      multiply i ψ (flipTest _ (Joint.mult (realTime i) (flipTest _ (frame i g)))) p := by
  rw [velocity,replace i _ _ p hz,derivative_forward,multiply_apply]
  change _ = Corr.forward ψ (fieldMom i p) *
    Joint.mult (realTime i) (flipTest _ (frame i g)) (lower n p)
  rw [Joint.mult_apply,time_flip]
  change _ = Corr.forward ψ (fieldMom i p) * (flipTest n (flipTest n (frame i g)) p * _)
  rw [flipTest_involutive]
  ring

end SpinGap.Pilot.ChargeBoundary
