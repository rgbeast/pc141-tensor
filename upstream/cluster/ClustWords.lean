module

public import ClustGeometry
public import TensorWightman.Cluster

@[expose] public section

/-! Exchange of two compactly smeared words using adjacent local
commutations. The points within either block need not be separated. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Cluster
open Profile Last Last.Bochner
open Reconstruction Wightman
open Corr (SpaceTest)
variable {ι : Type} {l : Filter ι} {z : ι → H4}
variable {L : Type}

export TensorWightman.QFT.Cluster (Compact compact_cons)

variable [AddCommGroup L] [Module ℂ L] {W : Functionals L}

export TensorWightman.QFT.Cluster (compact_dagger dagger_twice shift_adj shift_dagger)

variable (h : W.Local) (hz : Escapes l z)
include h hz

export TensorWightman.QFT.Cluster (swap_letter)

theorem swap_blocks {a r : Words L} (ha : Compact a) (hr : Compact r) (y : H4) :
    ∀ᶠ i in l, ∀ p : Words L,
      W.W (p ++ a ++ shiftWord (z i+y) r) = W.W (p ++ shiftWord (z i+y) r ++ a) :=
  TensorWightman.QFT.Cluster.swap_blocks h hz ha hr y

end SpinGap.Pilot.Cluster
