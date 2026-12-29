module

public import ClustDensity
public import TensorWightman.Cluster

@[expose] public section

/-! Uniform isometric bounds extend the projected cluster limit to
the full Hilbert space, in each variable successively. -/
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

export TensorWightman.QFT.Cluster (closed_left closed_right)

namespace WordSystem
variable (s : WordSystem M V)

variable [l.IsCountablyGenerated] (hz : Escapes l z)
include hz

theorem limit (u v : E) :
    Tendsto (fun i => ⟪u,M.shift (z i) v⟫_ℂ) l (𝓝 ⟪s.P u,v⟫_ℂ) :=
  TensorWightman.QFT.Cluster.WordSystem.limit s hz u v

end WordSystem

end SpinGap.Pilot.Cluster
