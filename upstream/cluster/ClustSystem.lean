module

public import ClustWords
public import ReconMotion
public import TensorWightman.Cluster

@[expose] public section

/-! The cluster argument needs translations of the words, locality
and forward support. No scalar or operator uniqueness is built in. -/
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

abbrev WordSystem (M : Motion E) (V : Cyclic W.kernel E) : Prop :=
  TensorWightman.QFT.Cluster.WordSystem M V

namespace WordSystem
export TensorWightman.QFT.Cluster.WordSystem (mk)
variable (s : WordSystem M V)
include s

omit [CompleteSpace E] in
lemma regular (u : E) : Regular M u :=
  TensorWightman.QFT.Cluster.WordSystem.regular s u

omit [CompleteSpace E] in
lemma exchange (hz : Escapes l z) {p q : Words L} (hp : Compact p) (hq : Compact q) :
    Exchange M (V.ket p) (V.ket q) (V.ket (dagger W.A q)) (V.ket (dagger W.A p)) l z :=
  TensorWightman.QFT.Cluster.WordSystem.exchange s hz hp hq

lemma compact_limit [l.IsCountablyGenerated] (hz : Escapes l z)
    {p q : Words L} (hp : Compact p) (hq : Compact q) :
    Tendsto (fun i => ⟪V.ket p,M.shift (z i) (V.ket q)⟫_ℂ) l
      (𝓝 ⟪((s.regular (V.ket p)).bochner.cut origin),V.ket q⟫_ℂ) :=
  TensorWightman.QFT.Cluster.WordSystem.compact_limit s hz hp hq

end WordSystem

end SpinGap.Pilot.Cluster
