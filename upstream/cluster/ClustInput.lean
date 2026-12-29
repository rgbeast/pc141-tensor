module

public import ClustTests
public import ReconCanonical
public import TensorWightman.ClusterTests

@[expose] public section

/-! Scalar routes to the spin-two implication with no mixed cluster
test. The diagonal criteria can be checked on compact words only. -/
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
    {R : Labels L} {Tag : Type} {r : Tag → ℕ} {D : ℝ} {G : Set L}

abbrev Basic (W : Functionals L) (R : Labels L) : Prop :=
  TensorWightman.QFT.Cluster.Basic W R

namespace Basic
export TensorWightman.QFT.Cluster.Basic (mk)

variable (h : Basic W R)

theorem equivalent : Conditions W R ↔ Basic W R ∧ (Mean W ∨ Sparse W) :=
  TensorWightman.QFT.Cluster.Basic.equivalent

include h in
theorem cluster [l.IsCountablyGenerated] (hu : Mean W ∨ Sparse W) (hz : Escapes l z) :
    Factor W l z :=
  TensorWightman.QFT.Cluster.Basic.cluster h hu hz

open Wightman.FieldsOn
variable (hu : Mean W ∨ Sparse W) (C : Reconstruction.Components W R r) (A : TensorData W R)

include h hu C in
theorem gap (hg : Submodule.span ℂ G = ⊤)
    (hq : ∀ i ∈ G, ScalarCharge W.W (A.T 0 0) i)
    (hD : 0 < D) (ht : ScalarThreshold W.W shiftTest A.T D) (p q : Words L) :
    SpectralZero (W.coefficient p q) {p | p ≠ 0 ∧ Last.square p < (D/2)^2} ∧
    SpectralZero (W.coefficient p q) {p | p 3 ∈ Ioo 0 (D/2)} :=
  Functionals.theorem_one (h.conditions hu) C A hg hq hD ht p q

include h hu C in
theorem edges (hg : Submodule.span ℂ G = ⊤)
    (hq : ∀ i ∈ G, ScalarCharge W.W (A.T 0 0) i) (he : W.Excited) :
    ∃ m Δ : ℝ, energyTests (fun p => W.coefficient p p) = Iic m ∧
      IsLeast (probeSupport W.W shiftTest A.T) Δ ∧
      (∀ b : ℝ, 0 < b → (ScalarThreshold W.W shiftTest A.T b ↔ b ≤ Δ)) ∧
      0 ≤ m ∧ m ≤ Δ ∧ Δ ≤ 2*m ∧ (0 < m ↔ 0 < Δ) :=
  Functionals.inequality_two (h.conditions hu) C A hg hq he

end Basic

end SpinGap.Pilot.Cluster
