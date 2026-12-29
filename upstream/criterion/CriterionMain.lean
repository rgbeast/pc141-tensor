module

public import CriterionLimit
public import CriterionEdges

@[expose] public section

/-! Finite table for the stress and spin tests combined with the
local test for vacuum multiplicity and fixed forward-spectrum window. -/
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

variable (b : Inputs W R (J : Set L) U N) (hu : IsOpen U) (hne : U.Nonempty)
    (A : Current W R) (C : Reconstruction.Components W R rank)
    (hg : Submodule.span ℂ (J : Set L) = ⊤)
    (hz : evaluate (W.W ∘ questions P W.A A.T J) = 0)
include b hu hne C hg hz

theorem Inputs.gap (hD : 0 < D) (p q : Words L) :
    SpectralZero (W.coefficient p q) {p | p ≠ 0 ∧ Last.square p < (D/2)^2} ∧
    SpectralZero (W.coefficient p q) {p | p 3 ∈ Ioo 0 (D/2)} :=
  theorem_one ((inputs_iff hu hne hg N).mp b) A C hg hz hD p q

theorem Inputs.edges
    (he : ∃ p ∈ selected (J : Set L) U N, W.W (dagger W.A p ++ p) ≠ conj (W.W p) * W.W p) :
    ∃ m Δ : ℝ, energyCuts W (J : Set L) U N = Iic m ∧
      spinCuts W W.A A.T J = Iic Δ ∧ IsLeast (probeSupport W.W shiftTest A.T) Δ ∧
      0 ≤ m ∧ m ≤ Δ ∧ Δ ≤ 2*m ∧ (0 < m ↔ 0 < Δ) := by
  have h := (inputs_iff hu hne hg N).mp b
  rw [evaluate_eq,P.zero h.covariant A] at hz
  have he' := ((as_spectrum (Reeh.system W.space.vectors h)).excited hu hne hg N).mpr he
  exact edge_sets h A C hg hz.1 he' hu hne N

end SpinGap.Pilot.Criterion
