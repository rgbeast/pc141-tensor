module

public import ClustCriteria
public import ClustAgreement
public import TensorWightman.ClusterTests

@[expose] public section

/-! The gap statements with the same fixed sequence of real smears
for positive energy, the vacuum test and the spectral bottom. -/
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

open Wightman.FieldsOn
variable {N : ℕ} (hg : Submodule.span ℂ G = ⊤) (h : W.Covariant R)
    (hl : W.Local) (hc : Checks W G (samples N))

include hg h hl hc

theorem sampled_limit [l.IsCountablyGenerated] (hz : Escapes l z) : Factor W l z :=
  TensorWightman.QFT.Cluster.sampled_limit hg h hl hc hz

variable (C : Reconstruction.Components W R r) (A : TensorData W R)
include C

theorem sampled_gap (hq : ∀ i ∈ G, ScalarCharge W.W (A.T 0 0) i)
    (hD : 0 < D) (ht : ScalarThreshold W.W shiftTest A.T D) (p q : Words L) :
    SpectralZero (W.coefficient p q) {p | p ≠ 0 ∧ Last.square p < (D/2)^2} ∧
    SpectralZero (W.coefficient p q) {p | p 3 ∈ Ioo 0 (D/2)} :=
  Functionals.theorem_one ((sampled_conditions hg N).mpr ⟨h,hl,hc⟩) C A hg hq hD ht p q

theorem sampled_edges (hq : ∀ i ∈ G, ScalarCharge W.W (A.T 0 0) i) (he : W.Excited) :
    ∃ m Δ : ℝ, sampledEnergy W G (samples N) = Iic m ∧
      IsLeast (probeSupport W.W shiftTest A.T) Δ ∧
      (∀ b : ℝ, 0 < b → (ScalarThreshold W.W shiftTest A.T b ↔ b ≤ Δ)) ∧
      0 ≤ m ∧ m ≤ Δ ∧ Δ ≤ 2*m ∧ (0 < m ↔ 0 < Δ) := by
  rw [(samples_determine N).energy hg h]
  exact Functionals.inequality_two ((sampled_conditions hg N).mpr ⟨h,hl,hc⟩) C A hg hq he

end SpinGap.Pilot.Cluster
