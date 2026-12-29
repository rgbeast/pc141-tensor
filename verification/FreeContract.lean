module

public import PC141FreeFinite

@[expose] public section

/-! These checks use the actual joint distributions from the massive free field. -/

noncomputable section
open Set
open TensorWightman.QFT TensorWightman.QFT.ComponentData TensorWightman.QFT.JointVacuum
open SpinGap.Pilot.Covariance (ranks)
open PC141.Tensor PC141.Tensor.Free

variable {m : ℝ} (hm : 0 < m)

example : WightmanAxioms (distributions hm) := PC141.Tensor.Free.axioms hm

example {M : Model (Space ranks)} (h : Represents (distributions hm) M) :
    bounds M = Iic m ∧ probeMass rank (distributions hm) = Ici (2*m) :=
  ⟨energy h,PC141.Tensor.Free.support hm⟩

include hm in
example : ∃ D : Kernels ranks, WightmanAxioms D ∧ Charge rank D ∧
    ∃ M : Model (Space ranks), Represents D M ∧ Gap M (2*m) ∧
      physicalSpectrum M = {z | z.im = 0 ∧ m ≤ z.re} := by
  obtain ⟨D,h,_,hc,_,_,_,M,k,_,_,hg,_,hs,_⟩ := saturation hm
  exact ⟨D,h,hc,M,k,hg,hs⟩

example (V : EuclideanStates.Windows (Fields.Index ranks)) (b : ℝ) :
    EuclideanStates.GramBound ((PC141.Tensor.Free.axioms hm).sampled V).gram b ↔ b ≤ m :=
  (gram_saturation hm V b).1

example {B : Kernels ranks} (k : WightmanAxioms B) (V : EuclideanStates.Windows (Fields.Index ranks))
    (he : (PC141.Tensor.Free.axioms hm).GramThrough k V 2)
    {M : Model (Space ranks)} (h : Represents B M) :
    physicalSpectrum M = {z | z.im = 0 ∧ m ≤ z.re} :=
  (degree_two_saturation k V he h).2.2.1

#print axioms PC141.Tensor.Free.degree_two_saturation
#print axioms PC141.Tensor.Free.gram_saturation
#print axioms PC141.Tensor.Free.axioms
#print axioms PC141.Tensor.Free.sharp
#print axioms PC141.Tensor.Free.saturation
