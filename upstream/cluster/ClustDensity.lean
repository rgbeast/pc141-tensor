module

public import ClustSystem
public import MultiWeak
public import TensorWightman.Cluster

@[expose] public section

/-! Compactly smeared words are total. Only one test at a time
must be approximated in the Schwartz topology. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Cluster
open TensorWightman.QFT.Wightman.FieldsOn (truncateTest truncate_limit)
open Profile Last Last.Bochner
open Reconstruction Wightman
open Corr (SpaceTest)
variable {ι : Type} {l : Filter ι} {z : ι → H4}
variable {L : Type} [AddCommGroup L] [Module ℂ L] {W : Functionals L}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {M : Motion E} {V : Cyclic W.kernel E}
open Wightman.FieldsOn

variable (V)

export TensorWightman.QFT.Cluster (vary)

lemma vary_continuous (p r : Words L) (i : L) : Continuous (vary V p r i) :=
  TensorWightman.QFT.Cluster.vary_continuous V p r i

export TensorWightman.QFT.Cluster (compact_extend)

lemma span_extend {D : Set E} (hD : IsClosed D)
    (hw : ∀ p : Words L, Compact p → V.ket p ∈ D) (hz : (0:E) ∈ D)
    (ha : ∀ x y, x ∈ D → y ∈ D → x+y ∈ D)
    (hs : ∀ c : ℂ, ∀ x ∈ D, c • x ∈ D) : ∀ u : E, u ∈ D :=
  TensorWightman.QFT.Cluster.span_extend V hD hw hz ha hs

end SpinGap.Pilot.Cluster
