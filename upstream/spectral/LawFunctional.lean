module

public import LawTransform
public import TensorWightman.Positive

@[expose] public section

/-! The distribution defined by a continuous unitary translation
orbit. Read the Fourier test against the scalar expectation. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v : E} {S T : Set H4}
namespace Bochner
open scoped FourierTransform

abbrev Regular (M : Motion E) (u : E) : Prop :=
  TensorWightman.QFT.Last.Bochner.Regular M u

export TensorWightman.QFT.Last.Bochner
  (orbit coefficient read vector orbit_norm coefficient_bound orbit_shift coefficient_hermitian)

export TensorWightman.QFT.Last.Bochner (read_smul read_conj)
end Bochner
end SpinGap.Pilot.Last
