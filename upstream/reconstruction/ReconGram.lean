module

public import LawTotal
public import TensorWightman.SpectralMeasure

@[expose] public section

/-! A positive kernel construction for a set of arbitrary cardinality.
Reality of the diagonal already implies Hermitian symmetry. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Reconstruction
open Profile Last Last.Bochner

variable {I : Type}

export TensorWightman.QFT.Reconstruction (form)

abbrev KernelPositive (K : I → I → ℂ) : Prop :=
  TensorWightman.QFT.Reconstruction.KernelPositive K

variable (K : I → I → ℂ) (f g z : I →₀ ℂ)

export TensorWightman.QFT.Reconstruction
  (form_add_left form_add_right form_smul_left form_smul_right form_single)

variable {K}

lemma KernelPositive.hermitian (h : KernelPositive K) :
    conj (form K g f) = form K f g :=
  TensorWightman.QFT.Reconstruction.KernelPositive.hermitian f g h

@[instance_reducible] def KernelPositive.core (h : KernelPositive K) : PreInnerProductSpace.Core ℂ (I →₀ ℂ) :=
  TensorWightman.QFT.Reconstruction.KernelPositive.core h

end SpinGap.Pilot.Reconstruction
