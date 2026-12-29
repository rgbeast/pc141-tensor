module

public import MultiInserted

@[expose] public section

/-! Tensor product of vacuum distributions and the exact zero-momentum slice at either end. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Multi
open Profile Tube
open Lists (Cut)
open Tests (tensor tensorRight tensorLeft atSlice)
open Modulation (Test)
open Schwartz (S)
open TensorWightman.QFT.Wightman.System (sharp prepend)
variable {n m l : ℕ}
open TensorWightman.QFT.Wightman.System (pin pin_apply)

def productKernel (P : Dist n) (Q : Dist m) : Kernel n m :=
  let B : Tests.Pairing (Points n) (Points m) ℂ := {
    A := {
      toFun := fun f => P f • Q
      map_add' := by intro f g; simp only [map_add]; exact _root_.add_smul _ _ _
      map_smul' := by intro c f; simp only [_root_.map_smul,RingHom.id_apply,smul_assoc] }
    first := fun g => P.continuous.mul continuous_const }
  (finite_kernel B).choose

lemma productKernel_eval (P : Dist n) (Q : Dist m) (f : RawTest n) (g : RawTest m) :
    productKernel P Q (tensor f g) = P f * Q g := by
  unfold productKernel
  exact (finite_kernel _).choose_spec f g

def pinned (P : Dist n) :=
  ∀ f g : RawTest n, (∀ q, total n q = 0 → f q = g q) → P f = P g

def switch (n m : ℕ) : Joint n m →L[ℂ] Joint m n :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.prodComm ℝ (Points m) (Points n))

def pinLeft (n m : ℕ) : Joint (n+1) m →L[ℂ] Joint (n+1) m :=
  let W := uncons n (Points m)
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ W).comp
    ((tensorRight heat).comp ((atSlice 0).comp
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ W.symm)))

lemma pinLeft_apply (F : Joint (n+1) m) (q : Sides (n+1) m) :
    pinLeft n m F q = heat (q.1 0) * F (prepend 0 (Fin.tail q.1),q.2) := rfl

lemma productKernel_pin {P : Dist (n+1)} (hp : pinned P) (Q : Dist m) :
    productKernel P Q = (productKernel P Q).comp (pinLeft n m) := by
  apply Tests.tensor_ext
  intro f g
  have he : pinLeft n m (tensor f g) = tensor (pin n f) g := by
    apply SchwartzMap.ext
    intro q
    rw [pinLeft_apply,Tests.tensor_apply,Tests.tensor_apply,pin_apply,mul_assoc]
  rw [ContinuousLinearMap.comp_apply,he,productKernel_eval,productKernel_eval]
  refine congrArg (· * Q g) (hp _ _ ?_)
  intro x hx
  rw [total_first] at hx
  rw [pin_apply,hx,TensorWightman.QFT.Wightman.System.heat_zero,one_mul,prepend,← hx,Fin.cons_self_tail]

lemma prod_left {P : Dist n} (hp : pinned P) (Q : Dist m) (F G : Joint n m)
    (he : ∀ q, total n q.1 = 0 → F q = G q) :
    productKernel P Q F = productKernel P Q G := by
  cases n with
  | zero =>
    exact congrArg _ (SchwartzMap.ext fun q => he q (total_zero _))
  | succ n =>
    rw [productKernel_pin hp Q]
    apply congrArg (productKernel P Q)
    apply SchwartzMap.ext
    intro q
    change pinLeft n m F q = pinLeft n m G q
    rw [pinLeft_apply,pinLeft_apply]
    exact congrArg (_ * ·) (he _ (by rw [total_first]; rfl))

lemma switch_apply (F : Joint n m) (q : Sides m n) : switch n m F q = F (q.2,q.1) := rfl

lemma prod_right (P : Dist n) {Q : Dist m} (hq : pinned Q) (F G : Joint n m)
    (he : ∀ q, total m q.2 = 0 → F q = G q) :
    productKernel P Q F = productKernel P Q G := by
  have hh : productKernel P Q = (productKernel Q P).comp (switch n m) := by
    apply Tests.tensor_ext
    intro f g
    have ht : switch n m (tensor f g) = tensor g f := SchwartzMap.ext fun q => mul_comm _ _
    rw [ContinuousLinearMap.comp_apply,ht,productKernel_eval,productKernel_eval,mul_comm]
  rw [hh]
  exact prod_left hq _ _ _ fun q => he (q.2,q.1)

def fromLeft (P : Dist n) (K : Kernel 0 m) : Kernel n m :=
  productKernel P (K.comp (tensorRight Lists.one))

def fromRight (Q : Dist m) (K : Kernel n 0) : Kernel n m :=
  productKernel (K.comp (tensorLeft Lists.one)) Q

lemma fromLeft_eval (P : Dist n) (K : Kernel 0 m) (f : RawTest n) (g : RawTest m) :
    fromLeft P K (tensor f g) = P f * K (tensor Lists.one g) := productKernel_eval _ _ _ _

lemma fromRight_eval (Q : Dist m) (K : Kernel n 0) (f : RawTest n) (g : RawTest m) :
    fromRight Q K (tensor f g) = K (tensor f Lists.one) * Q g := productKernel_eval _ _ _ _

lemma one_zero (p : Points 0) : Lists.one p = 1 := rfl

lemma fromLeft_three {P : Dist n} (hp : pinned P) (K : Kernel 0 m)
    (f : RawTest n) (h : Test) (g : RawTest m) :
    fromLeft P K (three f h g) = P (sharp f) * K (three Lists.one h g) := by
  let G := atSlice (0 : Points 0) (three Lists.one h g)
  have he : tensor Lists.one G = three Lists.one h g := by
    apply SchwartzMap.ext
    intro q
    change (1:ℂ) * three Lists.one h g (0,q.2) = _
    rw [one_mul,Subsingleton.elim (0 : Points 0) q.1]
  rw [← he,← fromLeft_eval]
  apply prod_left hp
  intro q hq
  change _ = conj (f q.1) * three Lists.one h g (0,q.2)
  rw [three_apply,three_apply,one_zero,map_one,one_mul]
  have ht : transfer n m q = transfer 0 m (0,q.2) := by
    change total n q.1 - total m q.2 = total 0 0 - total m q.2
    rw [hq,map_zero]
  rw [ht,mul_left_comm]

lemma fromRight_three {Q : Dist m} (hq : pinned Q) (K : Kernel n 0)
    (f : RawTest n) (h : Test) (g : RawTest m) :
    fromRight Q K (three f h g) = K (three f h Lists.one) * Q g := by
  let F := atSlice (0 : Points 0) (switch n 0 (three f h Lists.one))
  have he : tensor F Lists.one = three f h Lists.one := by
    apply SchwartzMap.ext
    intro q
    change three f h Lists.one (q.1,0) * (1:ℂ) = _
    rw [mul_one,Subsingleton.elim (0 : Points 0) q.2]
  rw [← he,← fromRight_eval]
  apply prod_right _ hq
  intro q hq'
  change _ = three f h Lists.one (q.1,0) * g q.2
  rw [three_apply,three_apply,one_zero,mul_one]
  have ht : transfer n m q = transfer n 0 (q.1,0) := by
    change total n q.1 - total m q.2 = total n q.1 - total 0 0
    rw [hq',map_zero]
  rw [ht,mul_assoc]

end SpinGap.Pilot.Multi
