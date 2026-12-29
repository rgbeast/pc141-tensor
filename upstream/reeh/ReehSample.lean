module

public import ReehCyclic
public import ReehTests
public import TensorWightman.ReehSchlieder

@[expose] public section

/-! A local total family with fixed nonnegative normalized smears.
The labels need only span. No covariance under boosts is used. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Reeh

export TensorWightman.QFT.Reeh (local_words countable_words selected selected_local)

open Profile Last Last.Bochner
open Reconstruction
open Corr (SpaceTest)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {W : Functionals L}
    {M : Motion E} {V : Cyclic W.kernel E}
open Cluster
variable {U : Set H4} {u : E} {l r : Words L} {G : Set L} {N : ℕ}
omit [AddCommGroup L] [Module ℂ L] in
theorem countable_selected (hg : G.Countable) (U : Set H4) (N : ℕ) :
    (selected G U N).Countable :=
  TensorWightman.QFT.Reeh.countable_selected hg U N

theorem Spectrum.sampled_total (s : Spectrum M V) (hu : IsOpen U) (hne : U.Nonempty)
    (hg : Submodule.span ℂ G = ⊤) (N : ℕ) :
    Total (fun p : selected G U N => V.ket p.1) :=
  TensorWightman.QFT.Reeh.Spectrum.sampled_total s hu hne hg N

theorem Spectrum.excited (s : Spectrum M V) (hu : IsOpen U) (hne : U.Nonempty)
    (hg : Submodule.span ℂ G = ⊤) (N : ℕ) : W.Excited ↔
    ∃ p ∈ selected G U N, W.W (dagger W.A p ++ p) ≠ conj (W.W p) * W.W p :=
  TensorWightman.QFT.Reeh.Spectrum.excited s hu hne hg N

end SpinGap.Pilot.Reeh
