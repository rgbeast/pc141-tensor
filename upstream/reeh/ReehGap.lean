module

public import ReehCriterion
public import ReehPatch

@[expose] public section

/-! A finite residual suffices for the Ward identity and both mass
bounds. The Wightman conditions and spin threshold remain separate. -/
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
namespace Current
variable (h : Conditions W R) (A : Current W R) (C : Reconstruction.Components W R rank)
    (ha : 0 < a) (hq : Window.Fits a q) (hf : WaveTest (NearZero a) f)
    (hg : Submodule.span ℂ (J : Set L) = ⊤) (hz : residual W A.T J q.test f = 0)
include h C ha hq hf hg hz

theorem gap (hd : 0 < D) (ht : ScalarThreshold W.W shiftTest A.T D) (p q : Words L) :
    SpectralZero (W.coefficient p q) {p | p ≠ 0 ∧ Last.square p < (D/2)^2} ∧
    SpectralZero (W.coefficient p q) {p | p 3 ∈ Ioo 0 (D/2)} :=
  Functionals.theorem_one h C (A.stress h hf hz) hg (A.charges h ha hq hf hz) hd ht p q

theorem operator_gap (hd : 0 < D) (ht : ScalarThreshold W.W shiftTest A.T D) :
    (physical h).J.projection {p | p ≠ 0 ∧ Last.square p < (D/2)^2} = 0 ∧
    (physical h).J.projection {p | p 3 ∈ Ioo 0 (D/2)} = 0 ∧
    (∃! H : W.Hilbert →ₗ.[ℂ] W.Hilbert, Generates (physical h) H ∧ IsSelfAdjoint H ∧
      (∀ z ∈ reducedSpectrum H (physical h).o, z.im = 0 ∧ D/2 ≤ z.re)) ∧
    (∀ u : W.Hilbert, ⟪(physical h).o.Ω,u⟫_ℂ = 0 → ∀ t : ℝ, 0 ≤ t →
      ‖System.heatOp (physical h) t u‖ ≤ Real.exp (-(D/2*t)) * ‖u‖) :=
  Functionals.operator_gap h C (A.stress h hf hz) hg (A.charges h ha hq hf hz) hd ht

theorem edges (he : W.Excited) :
    ∃ m Δ : ℝ, energyTests (fun p => W.coefficient p p) = Iic m ∧
      IsLeast (probeSupport W.W shiftTest A.T) Δ ∧
      (∀ b : ℝ, 0 < b → (ScalarThreshold W.W shiftTest A.T b ↔ b ≤ Δ)) ∧
      0 ≤ m ∧ m ≤ Δ ∧ Δ ≤ 2*m ∧ (0 < m ↔ 0 < Δ) :=
  Functionals.inequality_two h C (A.stress h hf hz) hg (A.charges h ha hq hf hz) he

end Current

end SpinGap.Pilot.Reeh
