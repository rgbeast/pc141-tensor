module

public import ClustAll
public import TensorWightman.Cluster

@[expose] public section

/-! Diagonal tests on compact words suffice to identify the entire
fixed subspace. This is an exact criterion, including degenerate
vacua before the tests are imposed. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Cluster
open Profile Last Last.Bochner
open Reconstruction Wightman
open Corr (SpaceTest)
variable {ι : Type} {l : Filter ι} {z : ι → H4}
variable {L : Type} [AddCommGroup L] [Module ℂ L] {W : Functionals L}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {V : Cyclic W.kernel E}

namespace WordSystem
variable (s : WordSystem M V)
include s

abbrev Simple (M : Motion E) (V : Cyclic W.kernel E) :=
  TensorWightman.QFT.Cluster.WordSystem.Simple M V

lemma diagonal_iff : Simple M V ↔ ∀ p : Words L, Compact p →
    ⟪s.P (V.ket p),V.ket p⟫_ℂ = conj (W.W p) * W.W p :=
  TensorWightman.QFT.Cluster.WordSystem.diagonal_iff s

lemma factorization [l.IsCountablyGenerated] (hs : Simple M V) (hz : Escapes l z) (u v : E) :
    Tendsto (fun i => ⟪u,M.shift (z i) v⟫_ℂ) l (𝓝 (⟪u,V.vacuum.Ω⟫_ℂ * ⟪V.vacuum.Ω,v⟫_ℂ)) :=
  TensorWightman.QFT.Cluster.WordSystem.factorization s hs hz u v

end WordSystem

end SpinGap.Pilot.Cluster
