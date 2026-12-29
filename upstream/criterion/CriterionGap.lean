module

public import CriterionTensor

@[expose] public section

/-! The joint, Hamiltonian and heat bounds from a single equality
in finitely many numerical inputs of degrees two to four. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Criterion
open Profile Last Last.Bochner
open Corr (SpaceTest)
open Reeh
variable {f g : SpaceTest} {S : Set H4} {p : H4}
open Cluster
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {u v : E} {μ : Measure H4}
open Reconstruction Wightman Wightman.FieldsOn
open Flux (Ix)
variable {L : Type} [AddCommGroup L] [Module ℂ L] {W : Functionals L}
    {R : Labels L} {V : Cyclic W.kernel E} {T : Ix → Ix → L}
    {B : L} {i j : Ix} {D : ℝ}
open ChargeBoundary
variable {a : ℝ} {q : Window} {J : Finset L} {Tag : Type} {rank : Tag → ℕ}
open Diagonal Reconstruction.Functionals
variable {G : Set L} {U : Set H4} {N : ℕ} {P : Probes D}

variable (h : Conditions W R) (A : Current W R) (C : Reconstruction.Components W R rank)
    (hg : Submodule.span ℂ (J : Set L) = ⊤)
    (hz : evaluate (W.W ∘ questions P W.A A.T J) = 0)

include h hg hz C

theorem theorem_one (hD : 0 < D) (p q : Words L) :
    SpectralZero (W.coefficient p q) {p | p ≠ 0 ∧ Last.square p < (D/2)^2} ∧
    SpectralZero (W.coefficient p q) {p | p 3 ∈ Ioo 0 (D/2)} := by
  rw [evaluate_eq,P.zero h.covariant A] at hz
  exact A.gap h C P.pos P.fits P.bump hg hz.1 hD hz.2 p q

theorem operator_gap (hD : 0 < D) :
    (physical h).J.projection {p | p ≠ 0 ∧ Last.square p < (D/2)^2} = 0 ∧
    (physical h).J.projection {p | p 3 ∈ Ioo 0 (D/2)} = 0 ∧
    (∃! H : W.Hilbert →ₗ.[ℂ] W.Hilbert, Generates (physical h) H ∧ IsSelfAdjoint H ∧
      (∀ z ∈ reducedSpectrum H (physical h).o, z.im = 0 ∧ D/2 ≤ z.re)) ∧
    (∀ u : W.Hilbert, ⟪(physical h).o.Ω,u⟫_ℂ = 0 → ∀ t : ℝ, 0 ≤ t →
      ‖System.heatOp (physical h) t u‖ ≤ Real.exp (-(D/2*t)) * ‖u‖) := by
  rw [evaluate_eq,P.zero h.covariant A] at hz
  exact A.operator_gap h C P.pos P.fits P.bump hg hz.1 hD hz.2

theorem ward :
    ∃ K : TensorData W R, K.T = A.T ∧
      (Functionals.components h C).family.EquationOne (Functionals.stress h K).tensor (-1) := by
  obtain ⟨⟨K,he,hc⟩,_⟩ := (finite_criterion P h A).mp hz
  rw [← he] at hc
  exact ⟨K,he,Functionals.ward h C K hg hc⟩

end SpinGap.Pilot.Criterion
