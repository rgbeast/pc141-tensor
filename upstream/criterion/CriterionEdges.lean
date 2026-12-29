module

public import CriterionChecks

@[expose] public section

/-! The two edges determined by one reading per energy window and
one finite table per candidate threshold. This includes a zero lower edge. -/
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

def spinCuts (W : Functionals L) (A : L →ₛₗ[starRingEnd ℂ] L)
    (T : Ix → Ix → L) (J : Finset L) :=
  {b : ℝ | b ≤ 0 ∨ evaluate (W.W ∘ questions (standard b) A T J) = 0}

variable (h : Conditions W R) (A : Current W R) (C : Reconstruction.Components W R rank)
    (hg : Submodule.span ℂ (J : Set L) = ⊤)
    (hz : Reeh.residual W A.T J P.q.test P.f = 0)
include h C hg hz

theorem inequality_two (he : W.Excited) :
    ∃ m Δ : ℝ, energyTests (fun p => W.coefficient p p) = Iic m ∧
      IsLeast (probeSupport W.W shiftTest A.T) Δ ∧
      (∀ b : ℝ, 0 < b → ∀ Q : Probes b,
        (evaluate (W.W ∘ questions Q W.A A.T J) = 0 ↔ b ≤ Δ)) ∧
      0 ≤ m ∧ m ≤ Δ ∧ Δ ≤ 2*m ∧ (0 < m ↔ 0 < Δ) := by
  obtain ⟨m,Δ,hm,hd,hb,hh⟩ := A.edges h C P.pos P.fits P.bump hg hz he
  have hn := (A.exact_criterion h P.pos P.fits P.bump).mp hz
  refine ⟨m,Δ,hm,hd,fun b hp Q => ?_,hh⟩
  rw [finite_criterion Q h A, and_iff_right hn,hb b hp]

theorem edge_sets (he : W.Excited) (hu : IsOpen U) (hne : U.Nonempty) (N : ℕ) :
    ∃ m Δ : ℝ, energyCuts W (J : Set L) U N = Iic m ∧
      spinCuts W W.A A.T J = Iic Δ ∧ IsLeast (probeSupport W.W shiftTest A.T) Δ ∧
      0 ≤ m ∧ m ≤ Δ ∧ Δ ≤ 2*m ∧ (0 < m ↔ 0 < Δ) := by
  obtain ⟨m,Δ,hm,hd,hb,hh⟩ := inequality_two h A C hg hz he
  rw [energy_eq hu hne hg N h]
  refine ⟨m,Δ,hm,?_,hd,hh⟩
  ext b
  change (_ ∨ _) ↔ b ≤ Δ
  by_cases hp : 0 < b
  · rw [hb b hp,or_iff_right (not_le.mpr hp)]
  · have hn := not_lt.mp hp
    exact ⟨fun _ => hn.trans (hh.1.trans hh.2.1),fun _ => Or.inl hn⟩

end SpinGap.Pilot.Criterion
