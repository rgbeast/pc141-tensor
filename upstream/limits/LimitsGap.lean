module

public import LimitsScheme

@[expose] public section

/-! The gap theorem in the limit of stationary scalar vacuum data.
The approximating theories need no Lorentz symmetry, exact locality,
threshold, cluster property or normalized stress tensor. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Limits
open Profile Last Last.Bochner
open Reconstruction Wightman
open Corr (SpaceTest)
variable {L : Type} [AddCommGroup L] [Module ℂ L]
    {R : Labels L} {W : Functionals L} {X : ℕ → Functionals L}
    {A : L →ₛₗ[starRingEnd ℂ] L} {w : Words L → ℂ}
open Criterion Cluster
variable {S : Set H4} {f g : SpaceTest} {p q : Words L}
open Reeh Wightman.FieldsOn
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {V : Cyclic W.kernel E} {D : ℝ} {G : Set L} {U : Set H4} {N : ℕ}
open Diagonal Reconstruction.Functionals
open Flux (Ix)
variable {Tag : Type} {rank : Tag → ℕ} {J : Finset L} {T : Ix → Ix → L}
    {P : Probes D}
namespace Scheme
variable {K : Kinematics A R rank}
    (s : Scheme X A K J U N f P) (h : Approaches X A w)
    (hs : ∀ n, Stationary (X n)) (hu : IsOpen U) (hne : U.Nonempty)
    (hg : Submodule.span ℂ (J : Set L) = ⊤) (hf : Mask futureSetᶜ f)
include s h hs hu hne hg hf

theorem gap (hD : 0 < D) (p q : Words L) :
    SpectralZero (fun x => w (dagger A p ++ shiftWord x q)) (lowMass (D/2)) ∧
    SpectralZero (fun x => w (dagger A p ++ shiftWord x q)) (energyWindow (D/2)) :=
  Criterion.theorem_one (s.conditions h hs hu hne hg hf) (K.current rfl)
    (K.components rfl) hg (h.scores_iff.mp s.vanishing) hD p q

theorem ward : ∃ c : Conditions h.limit R, ∃ B : TensorData h.limit R, B.T = K.T ∧
    (Functionals.components c (K.components rfl)).family.EquationOne
      (Functionals.stress c B).tensor (-1) :=
  ⟨s.conditions h hs hu hne hg hf,Criterion.ward _ (K.current rfl)
    (K.components rfl) hg (h.scores_iff.mp s.vanishing)⟩

theorem operator_gap (hD : 0 < D) :
    ∃ c : Conditions h.limit R,
    (physical c).J.projection (lowMass (D/2)) = 0 ∧
    (physical c).J.projection (energyWindow (D/2)) = 0 ∧
    (∃! H : h.limit.Hilbert →ₗ.[ℂ] h.limit.Hilbert, Generates (physical c) H ∧ IsSelfAdjoint H ∧
      (∀ z ∈ reducedSpectrum H (physical c).o, z.im = 0 ∧ D/2 ≤ z.re)) ∧
    (∀ u : h.limit.Hilbert, ⟪(physical c).o.Ω,u⟫_ℂ = 0 → ∀ t : ℝ, 0 ≤ t →
      ‖System.heatOp (physical c) t u‖ ≤ Real.exp (-(D/2*t)) * ‖u‖) :=
  ⟨s.conditions h hs hu hne hg hf,Criterion.operator_gap _ (K.current rfl)
    (K.components rfl) hg (h.scores_iff.mp s.vanishing) hD⟩

theorem edges (he : ∃ p : Words L, w (dagger A p ++ p) ≠ conj (w p) * w p) :
    ∃ m Δ : ℝ, energyCuts h.limit (J : Set L) U N = Iic m ∧
      spinCuts h.limit A K.T J = Iic Δ ∧ IsLeast (probeSupport w shiftTest K.T) Δ ∧
      0 ≤ m ∧ m ≤ Δ ∧ Δ ≤ 2*m ∧ (0 < m ↔ 0 < Δ) := by
  have c := s.conditions h hs hu hne hg hf
  have hz := h.scores_iff.mp s.vanishing
  let B := K.current (show h.limit.A = A from rfl)
  have he' : evaluate (h.limit.W ∘ questions P h.limit.A B.T J) = 0 := hz
  rw [evaluate_eq,P.zero c.covariant B] at he'
  exact edge_sets c B (K.components rfl) hg he'.1 he hu hne N

end Scheme

end SpinGap.Pilot.Limits
