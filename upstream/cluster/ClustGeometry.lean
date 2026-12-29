module

public import ClustAtom
public import ReconTranslation
public import TensorWightman.Cluster

@[expose] public section

/-! Spacelike escape with arbitrary bounded perturbations of the
endpoints. The permitted time component can grow without bound. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Cluster
open Profile Last Last.Bochner
open Reconstruction Wightman
open Corr (SpaceTest)
variable {ι : Type} {l : Filter ι} {z : ι → H4}

export TensorWightman.QFT.Cluster (margin)

abbrev Escapes (l : Filter ι) (z : ι → H4) :=
  TensorWightman.QFT.Cluster.Escapes l z

export TensorWightman.QFT.Cluster
  (extent spaceMap extent_cont outside_cone shift_support shift_compact)

lemma Escapes.separate (h : Escapes l z) {f g : SpaceTest} (hf : HasCompactSupport ⇑f)
    (hg : HasCompactSupport ⇑g) (y : H4) :
    ∀ᶠ i in l, Separate f (shiftTest (z i + y) g) :=
  TensorWightman.QFT.Cluster.Escapes.separate h hf hg y

export TensorWightman.QFT.Cluster (ray)

lemma ray_escapes : Escapes atTop ray :=
  TensorWightman.QFT.Cluster.ray_escapes

end SpinGap.Pilot.Cluster
