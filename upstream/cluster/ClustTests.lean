module

public import ClustAverage
public import ReconSpectrum
public import TensorWightman.ClusterTests

@[expose] public section

/-! Three scalar characterizations of a simple invariant vacuum.
Both diagonal versions only use compactly smeared words. -/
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

export TensorWightman.QFT.Cluster (Mean Sparse Factor SomeSequence)

namespace WordSystem
variable (s : WordSystem M V)
include s

theorem mean_iff : Simple M V ↔ Mean W :=
  TensorWightman.QFT.Cluster.WordSystem.mean_iff s

theorem sparse_iff : Simple M V ↔ Sparse W :=
  TensorWightman.QFT.Cluster.WordSystem.sparse_iff s

theorem all_sequences [l.IsCountablyGenerated] (hs : Simple M V) (hz : Escapes l z) :
    Factor W l z :=
  TensorWightman.QFT.Cluster.WordSystem.all_sequences s hs hz

theorem some_iff : Simple M V ↔ SomeSequence W :=
  TensorWightman.QFT.Cluster.WordSystem.some_iff s

end WordSystem

end SpinGap.Pilot.Cluster
