module

public import ClustUnique
public import TensorWightman.ClusterTests

@[expose] public section

/-! A Fourier average of one scalar correlation measures its atom
at zero without assuming a cluster property. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Cluster
open Profile Last Last.Bochner
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v a b : E}

export TensorWightman.QFT.Cluster (average shrink)

lemma average_limit (h : Regular M u) :
    Tendsto (average (pair M u u)) atTop (𝓝 ⟪h.bochner.cut origin,u⟫_ℂ) :=
  TensorWightman.QFT.Cluster.average_limit h

end SpinGap.Pilot.Cluster
