module

public import ReconSystem
public import TensorWightman.Uniqueness

@[expose] public section

/-! The cyclic realization is unique up to a unique unitary carrying
each word to the corresponding word. This map intertwines the fields
on the polynomial domains and the full affine group. -/
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Reconstruction
open Profile Last Last.Bochner Wightman
open Corr (SpaceTest)

variable {L : Type} [AddCommGroup L] [Module ℂ L]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {W : Functionals L} (V : Cyclic W.kernel E)
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace E] [CompleteSpace F] (Y : Cyclic W.kernel F)
    {R : Labels L} (h : Conditions W R)

namespace Cyclic

theorem unitary : ∃! U : E ≃ₗᵢ[ℂ] F, ∀ l, U (V.ket l) = Y.ket l :=
  TensorWightman.QFT.Reconstruction.Cyclic.unitary V Y

lemma intertwines_field (i : L) (f : SpaceTest) (u : V.domain) :
    V.transport Y (V.field i f u) = Y.field i f (V.transport Y u) :=
  TensorWightman.QFT.Reconstruction.Cyclic.intertwines_field V Y i f u

lemma intertwines_motion (g : Frame) (u : E) :
    V.identify Y (V.action h.covariant g u) = Y.action h.covariant g (V.identify Y u) :=
  TensorWightman.QFT.Reconstruction.Cyclic.intertwines_motion V Y h g u

end Cyclic

end SpinGap.Pilot.Reconstruction
