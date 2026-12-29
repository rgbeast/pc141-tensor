module

public import PC141Tensor
public import TensorWightman.LabelPullback
public import NormalizationMain

@[expose] public section

/-!
# An actual scalar field and its rank-two stress tensor

This file turns the free Fock construction in PC-141 into bona fide joint
distributions, including mixed correlators of arbitrary order. The real
Lorentz law holds for every element of the proper orthochronous group.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
open TensorWightman TensorWightman.QFT TensorWightman.QFT.Reconstruction
open TensorWightman.QFT.ComponentData
open TensorWightman.QFT.TensorLabels (vector)
open SpinGap.Pilot.Fock (Label)
open SpinGap.Pilot.Covariance (ranks)
open SpinGap.Pilot.Null (entry U)

namespace PC141.Tensor.Free

variable {m : ℝ}

abbrev functionals (m : ℝ) : Functionals Label := SpinGap.Pilot.Fock.data m

abbrev lorentz : Labels Label := SpinGap.Pilot.Covariance.labels

theorem conditions (hm : 0 < m) : Conditions (functionals m) lorentz :=
  SpinGap.Pilot.Locality.conditions hm

lemma column (a : Last.Proper) (i j : Fin 4) :
    vector a (Fields.unitVec i) j = (entry (SpinGap.Pilot.Covariance.linear a (U i)) j : ℂ) :=
  SpinGap.Pilot.Null.vector_entry a i j

theorem transformation (a : Last.Proper) (s : Fields.Index ranks) :
    lorentz.transform a (SpinGap.Pilot.Covariance.components s) =
      Wightman.contract SpinGap.Pilot.Covariance.components (Fields.act (vector a) (Fields.basis s)) :=
  SpinGap.Pilot.Covariance.component_action a s

def fields (m : ℝ) : TensorLabels.Multiplet ranks (functionals m) lorentz :=
  ⟨SpinGap.Pilot.Covariance.components,SpinGap.Pilot.Covariance.component_real,transformation⟩

def distributions (hm : 0 < m) : Kernels ranks :=
  (fields m |>.data (conditions hm)).D

theorem axioms (hm : 0 < m) : WightmanAxioms (distributions hm) :=
  (fields m).axioms (conditions hm)

def embed (l : ComponentList ranks) : Words Label := l.map fun p => (SpinGap.Pilot.Covariance.components p.1,p.2)

theorem evaluate (hm : 0 < m) (l : ComponentList ranks) :
    read (distributions hm) l = (SpinGap.Pilot.Fock.data m).W (embed l) :=
  (fields m).read (conditions hm) l

end PC141.Tensor.Free
