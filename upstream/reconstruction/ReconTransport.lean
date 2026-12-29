module

public import ReconUnique
public import TensorWightman.Uniqueness

@[expose] public section

/-! Compatibility of the unique word-preserving unitary with all
Borel projections and with the graph of the physical generator. -/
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

lemma intertwines_projection {S : Set H4} (hS : MeasurableSet S) (u : E) :
    V.identify Y ((V.data h).J.projection S u) =
      (Y.data h).J.projection S (V.identify Y u) :=
  TensorWightman.QFT.Reconstruction.Cyclic.intertwines_projection V Y h hS u

variable {H : E →ₗ.[ℂ] E} {K : F →ₗ.[ℂ] F}

lemma transport_graph (hu : Generates (V.data h) H) (hk : Generates (Y.data h) K)
    {u v : E} (huv : (u,v) ∈ H.graph) : (V.identify Y u,V.identify Y v) ∈ K.graph :=
  TensorWightman.QFT.Reconstruction.Cyclic.transport_graph V Y h hu hk huv

theorem intertwines_generator (hu : Generates (V.data h) H) (hk : Generates (Y.data h) K)
    (u v : E) : (u,v) ∈ H.graph ↔ (V.identify Y u,V.identify Y v) ∈ K.graph :=
  TensorWightman.QFT.Reconstruction.Cyclic.intertwines_generator V Y h hu hk u v

end Cyclic

end SpinGap.Pilot.Reconstruction
