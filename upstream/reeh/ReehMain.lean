module

public import ReehGap
public import ReehOriginal

@[expose] public section

/-! Scalar input criteria with the simplicity check in any open patch. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Reeh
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
open Flux (Ix)
variable {R : Labels L} {f g : SpaceTest} {T : Ix → Ix → L} {B : L}
open ChargeBoundary Wightman.FieldsOn
variable {a : ℝ} {q : Window} {φ ψ τ : SpaceTest} {x : H4} {D : ℝ}
variable {J : Finset L} {Tag : Type} {rank : Tag → ℕ}
open Diagonal Reconstruction.Functionals
namespace Base

variable (h : Base W R (J : Set L) U N) (hu : IsOpen U) (hne : U.Nonempty)
    (A : Current W R) (C : Reconstruction.Components W R rank)
    (ha : 0 < a) (hq : Window.Fits a q) (hf : WaveTest (NearZero a) f)
    (hg : Submodule.span ℂ (J : Set L) = ⊤) (hz : residual W A.T J q.test f = 0)
include h hu hne C ha hq hf hg hz

theorem gap (hd : 0 < D) (ht : ScalarThreshold W.W shiftTest A.T D) (p r : Words L) :
    SpectralZero (W.coefficient p r) {p | p ≠ 0 ∧ Last.square p < (D/2)^2} ∧
    SpectralZero (W.coefficient p r) {p | p 3 ∈ Ioo 0 (D/2)} :=
  A.gap ((base_iff hu hne hg N).mp h) C ha hq hf hg hz hd ht p r

theorem edges (he : W.Excited) :
    ∃ m Δ : ℝ, sampledEnergy W (J : Set L) (smears U N) = Iic m ∧
      IsLeast (probeSupport W.W shiftTest A.T) Δ ∧
      (∀ b : ℝ, 0 < b → (ScalarThreshold W.W shiftTest A.T b ↔ b ≤ Δ)) ∧
      0 ≤ m ∧ m ≤ Δ ∧ Δ ≤ 2*m ∧ (0 < m ↔ 0 < Δ) := by
  have hc := (base_iff hu hne hg N).mp h
  rw [patch_energy (system W.space.vectors hc) hu hne hg N]
  exact A.edges hc C ha hq hf hg hz he

end Base

end SpinGap.Pilot.Reeh
