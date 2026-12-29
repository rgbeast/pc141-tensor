module

public import CriterionGap
public import CriterionError

@[expose] public section

/-! Only the queried entries of approximating arrays have to converge.
These arrays need not obey positivity, covariance or the field equations. -/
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

variable {ι : Type} {l : Filter ι} [l.NeBot] {x : ι → Index J → ℂ}
    (h : Conditions W R) (A : Current W R)
    (hx : ∀ i, Tendsto (fun n => x n i) l (𝓝 (W.W (questions P W.A A.T J i))))
    (he : Tendsto (fun n => evaluate (x n)) l (𝓝 0))
include hx he

theorem limit_eq : evaluate (W.W ∘ questions P W.A A.T J) = 0 := by
  have ht : Tendsto x l (𝓝 (W.W ∘ questions P W.A A.T J)) := tendsto_pi_nhds.mpr hx
  exact tendsto_nhds_unique (((continuous_evaluate J).tendsto _).comp ht) he

include h in
theorem limit_criterion :
    Normalized W R A.T J ∧ ScalarThreshold W.W shiftTest A.T D :=
  (finite_criterion P h A).mp (limit_eq A hx he)

variable (C : Reconstruction.Components W R rank) (hg : Submodule.span ℂ (J : Set L) = ⊤)
include h C hg

theorem limit_gap (hD : 0 < D) (p q : Words L) :
    SpectralZero (W.coefficient p q) {p | p ≠ 0 ∧ Last.square p < (D/2)^2} ∧
    SpectralZero (W.coefficient p q) {p | p 3 ∈ Ioo 0 (D/2)} :=
  theorem_one h A C hg (limit_eq A hx he) hD p q

theorem limit_operator (hD : 0 < D) :
    (physical h).J.projection {p | p ≠ 0 ∧ Last.square p < (D/2)^2} = 0 ∧
    (physical h).J.projection {p | p 3 ∈ Ioo 0 (D/2)} = 0 ∧
    (∃! H : W.Hilbert →ₗ.[ℂ] W.Hilbert, Generates (physical h) H ∧ IsSelfAdjoint H ∧
      (∀ z ∈ reducedSpectrum H (physical h).o, z.im = 0 ∧ D/2 ≤ z.re)) ∧
    (∀ u : W.Hilbert, ⟪(physical h).o.Ω,u⟫_ℂ = 0 → ∀ t : ℝ, 0 ≤ t →
      ‖System.heatOp (physical h) t u‖ ≤ Real.exp (-(D/2*t)) * ‖u‖) :=
  operator_gap h A C hg (limit_eq A hx he) hD

end SpinGap.Pilot.Criterion
