module

public import ClustFilter
public import TensorWightman.Cluster

@[expose] public section

/-! At each fixed test point the two integrands agree eventually.
The time of agreement may depend on the point. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Cluster
open Profile Last Last.Bochner
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v a b : E}
variable {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {z : ι → H4}

export TensorWightman.QFT.Cluster (Exchange pair_cont pair_le read_difference)

lemma smooth_limit [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : Law M u μ) (k : Law M a ν) (hv : Regular M v) (hb : Regular M b)
    (he : Exchange M u v a b l z) (f : Test) :
    Tendsto (fun i => filtered h v f (z i) - filtered k b (fun p => f (-p)) (-(z i))) l
      (𝓝 0) :=
  TensorWightman.QFT.Cluster.smooth_limit h k hv hb he f

end SpinGap.Pilot.Cluster
