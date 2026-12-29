module

public import LawSpectrum
public import TensorWightman.Cluster

@[expose] public section

/-! Smooth filters separate a positive-energy translation
coefficient from a reversed one. No gap at zero is needed. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Cluster
open Profile Last Last.Bochner
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v a b : E}

export TensorWightman.QFT.Cluster (inverse_change readAt pair filtered)

lemma direct [IsFiniteMeasure μ] (h : Law M u μ) (v : E) (f : Test) (z : H4) :
    readAt (pair M u v) f z = filtered h v f z :=
  TensorWightman.QFT.Cluster.direct h v f z

lemma reversed [IsFiniteMeasure μ] (h : Law M u μ) (v : E) (f : Test) (z : H4) :
    readAt (fun x => pair M u v (-x)) f z = filtered h v (fun p => f (-p)) (-z) :=
  TensorWightman.QFT.Cluster.reversed h v f z

end SpinGap.Pilot.Cluster
