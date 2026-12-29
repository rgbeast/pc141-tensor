module

public import ReehRegion
public import TensorWightman.ReehSchlieder

@[expose] public section

/-! Local determination of a tempered distribution by the fixed
countable family, keeping the entire support inside the chosen open set. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Reeh

export TensorWightman.QFT.Reeh (sample_vanish smears smears_countable smears_inside local_insert)

open Profile Last Last.Bochner
open Reconstruction Cluster
open Corr (SpaceTest)
open ChargeBoundary
variable {L : Type} {U : Set H4} {f : SpaceTest} {x y : H4} {N : ℕ}
open Metric

theorem local_determine (hu : IsOpen U) (D : SpaceTest →L[ℂ] ℂ)
    (h : ∀ g ∈ samples N, tsupport g ⊆ U → D g = 0) (hf : Inside U f) : D f = 0 :=
  TensorWightman.QFT.Reeh.local_determine hu D h hf

end SpinGap.Pilot.Reeh
