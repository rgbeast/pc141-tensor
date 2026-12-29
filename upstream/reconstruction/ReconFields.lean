module

public import ReconDomain
public import ReconWords
public import TensorWightman.Representation

@[expose] public section

/-! Wightman fields as operators on a common dense polynomial domain.
The adjoint prescription proves well-definedness even in the
presence of linear relations and of zero-norm words. -/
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

lemma adjoint (i : L) (f : SpaceTest) (u v : V.domain) :
    ⟪(V.field i f u : E),(v : E)⟫_ℂ =
      ⟪(u : E),(V.field (W.A i) (Corr.adj f) v : E)⟫_ℂ :=
  TensorWightman.QFT.Reconstruction.Cyclic.adjoint V i f u v

lemma locality (h : W.Local) (i j : L) (f g : SpaceTest)
    (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g) (hs : Separate f g) (u : V.domain) :
    V.field i f (V.field j g u) = V.field j g (V.field i f u) :=
  TensorWightman.QFT.Reconstruction.Cyclic.locality V h i j f g hf hg hs u

lemma recover (l : Words L) :
    ⟪V.ket [],(Wightman.word V.field (V.element []) l : E)⟫_ℂ = W.W l :=
  TensorWightman.QFT.Reconstruction.Cyclic.recover V l

end Cyclic

end SpinGap.Pilot.Reconstruction
