module

public import ReehSample
public import TensorWightman.ReehSchlieder

@[expose] public section

/-! Commuting a finite family of compact words with all words made
in one common spacelike exterior region. No support assumption is
required on the remaining spectators. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Reeh

export TensorWightman.QFT.Reeh
  (exterior Within exterior_open exterior_inhabited eventually_within exterior_letter
   exterior_pair)

open Profile Last Last.Bochner
open Reconstruction
open Corr (SpaceTest)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {W : Functionals L}
    {M : Motion E} {V : Cyclic W.kernel E}
open Cluster
variable {U : Set H4} {u : E} {l r : Words L} {G : Set L} {N : ℕ}
open Wightman
variable {I : Type} [Fintype I] {p : I → Words L} {c : I → ℂ}
variable {B : ℝ} (hl : W.Local)
include hl

theorem common_exterior (hp : ∀ i, Compact (p i)) :
    ∃ U : Set H4, IsOpen U ∧ U.Nonempty ∧ ∀ r, Localized U r → ∀ l i,
      W.W (l ++ p i ++ r) = W.W (l ++ r ++ p i) :=
  TensorWightman.QFT.Reeh.common_exterior hl hp

end SpinGap.Pilot.Reeh
