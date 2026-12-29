module

public import ReconSpectrum
public import LawEdges
public import TensorWightman.Reconstruction

@[expose] public section

/-! The Hilbert space representation constructed from vacuum functions
implements the exact common-domain interface used in the Ward proof. -/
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

lemma covariance (g : Frame) (i : L) (f : SpaceTest) (v : V.domain) :
    V.action h g (V.field i f v : E) =
      (V.field (R.onLabel g i) (g.onTest f) ⟨V.action h g v,V.invariant h g v.2⟩ : E) :=
  TensorWightman.QFT.Reconstruction.Cyclic.covariance V h g i f v

variable (t : Conditions W R)

abbrev fields (t : Conditions W R) : FieldsOn (V.data t) L :=
  TensorWightman.QFT.Reconstruction.Cyclic.fields V t

theorem vacuum_words : (V.fields t).vacuumWord = W.W :=
  TensorWightman.QFT.Reconstruction.Cyclic.vacuum_words V t

end Cyclic

end SpinGap.Pilot.Reconstruction
