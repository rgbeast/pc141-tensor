module

public import ClustTests
public import ReconCanonical
public import TensorWightman.ClusterTests

@[expose] public section

/-! In a given Wightman representation the cluster property follows
from the operator hypotheses, prior to any charge or gap argument. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Cluster
open Profile Last Last.Bochner
open Wightman Reconstruction
open Corr (SpaceTest)
variable {L E : Type} [AddCommGroup L] [Module ℂ L]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {d : Last.Data E} {Tag : Type} {r : Tag → ℕ}
    {F : FieldsOn d L} (C : F.Components r)
    {ι : Type} {l : Filter ι} {z : ι → H4}
open Original

export TensorWightman.QFT.Cluster (original original_simple)

include C in
theorem original_limit [l.IsCountablyGenerated] (hz : Escapes l z) (u v : E) :
    Tendsto (fun i => ⟪u,d.M.shift (z i) v⟫_ℂ) l
      (𝓝 (⟪u,d.o.Ω⟫_ℂ * ⟪d.o.Ω,v⟫_ℂ)) :=
  TensorWightman.QFT.Cluster.original_limit C hz u v

include C in
theorem original_words [l.IsCountablyGenerated] (hz : Escapes l z) (p q : Words L) :
    Tendsto (fun i => F.vacuumWord (dagger F.adjointLabel p ++ shiftWord (z i) q))
      l (𝓝 (conj (F.vacuumWord p) * F.vacuumWord q)) :=
  TensorWightman.QFT.Cluster.original_words C hz p q

theorem original_mean : Mean (functionals C) :=
  TensorWightman.QFT.Cluster.original_mean C

theorem original_sequence : SomeSequence (functionals C) :=
  TensorWightman.QFT.Cluster.original_sequence C

end SpinGap.Pilot.Cluster
