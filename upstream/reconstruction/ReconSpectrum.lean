module

public import ReconMotion
public import LawSpectrum
public import TensorWightman.Representation

@[expose] public section

/-! Scalar spectrum condition and clustering. The vacuum vector,
strongly continuous translations and the full spectral resolution
are constructed from the data on words. -/
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Reconstruction
open Profile Last Last.Bochner Wightman
open Corr (SpaceTest)

variable {L : Type} [AddCommGroup L] [Module ℂ L]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {W : Functionals L} (V : Cyclic W.kernel E)
variable {R : Labels L}

abbrev Conditions (W : Functionals L) (R : Labels L) : Prop :=
  TensorWightman.QFT.Reconstruction.Conditions W R

namespace Conditions
export TensorWightman.QFT.Reconstruction.Conditions (mk)
end Conditions

namespace Cyclic
open TensorWightman.QFT.Reconstruction.Cyclic (vacuum)
variable [CompleteSpace E] (h : Conditions W R)

theorem tests (h : Conditions W R) :
    VacuumTests (V.motion h.covariant) V.vacuum V.ket :=
  TensorWightman.QFT.Reconstruction.Cyclic.tests V h

abbrev data (h : Conditions W R) :=
  TensorWightman.QFT.Reconstruction.Cyclic.data V h

end Cyclic

end SpinGap.Pilot.Reconstruction
