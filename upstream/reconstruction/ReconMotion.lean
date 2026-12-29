module

public import ReconAction
public import ReconFields
public import LawCyclic
public import TensorWightman.Representation

@[expose] public section

/-! The affine group acts isometrically on the reconstructed Hilbert
space. Its action on generators determines it everywhere. -/
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Reconstruction
open Profile Last Last.Bochner Wightman
open Corr (SpaceTest)

variable {L : Type} [AddCommGroup L] [Module ℂ L]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {W : Functionals L} (V : Cyclic W.kernel E)

namespace Cyclic
variable [CompleteSpace E] {R : Labels L} (h : W.Covariant R)

include h in
theorem implements (g : Frame) :
    ∃ U : E →ₗᵢ[ℂ] E, ∀ l, U (V.ket l) = V.ket (R.act g l) :=
  TensorWightman.QFT.Reconstruction.Cyclic.implements V h g

lemma onto (g : Frame) : Surjective (V.action h g) :=
  TensorWightman.QFT.Reconstruction.Cyclic.onto V h g

abbrev motion (h : W.Covariant R) : Last.Motion E :=
  TensorWightman.QFT.Reconstruction.Cyclic.motion V h

end Cyclic

end SpinGap.Pilot.Reconstruction
