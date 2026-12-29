module

public import CriterionArray

@[expose] public section

/-! Exact test arrays for original and reconstructed stress tensors.
The proof uses the operator realization only to interpret the scalar test. -/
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
    {B C : L} {i j : Ix} {D : ℝ}
open ChargeBoundary
variable {a : ℝ} {q : Window} {J : Finset L} {Tag : Type} {rank : Tag → ℕ}

variable (P : Probes D)
open Diagonal Reconstruction.Functionals

theorem current_iff (h : Conditions W R) (A : Current W R) (hD : 0 < D) :
    evaluate (W.W ∘ questions P W.A A.T J) = 0 ↔
      ∃ K : TensorData W R, K.T = A.T ∧
        (∀ B ∈ J, (Functionals.stress h K).Commutator B) ∧
        (Functionals.stress h K).tensor.spin.map KL.mass (Ioo 0 D) = 0 := by
  have he (K : TensorData W R) (B : L) :
      ScalarCharge W.W (K.T 0 0) B ↔ (Functionals.stress h K).Commutator B :=
    (charge_iff h K P.pos P.fits P.bump B).symm.trans
      (operator_charge_iff h K P.pos P.fits P.bump B)
  rw [finite_criterion P h A]
  constructor
  · rintro ⟨⟨K,ht,hc⟩,hz⟩
    rw [← ht] at hc hz
    exact ⟨K,ht,fun B hb => (he K B).mp (hc B hb),(spin_test h K hD).mp hz⟩
  · rintro ⟨K,ht,hc,hz⟩
    rw [← ht]
    exact ⟨⟨K,rfl,fun B hb => (he K B).mpr (hc B hb)⟩,(spin_test h K hD).mpr hz⟩

open Original
variable {d : Last.Data E} {F : FieldsOn d L}

theorem original_iff (C : F.Components rank) (h : Compatible F R)
    (A : F.CompactStress) (hD : 0 < D) :
    evaluate ((functionals C).W ∘ questions P (functionals C).A A.T J) = 0 ↔
      (∀ B ∈ J, A.Commutator B) ∧ A.tensor.spin.map KL.mass (Ioo 0 D) = 0 := by
  let K := h.stress C A
  let X : Current (functionals C) R := ⟨K.T,K.real,K.boostLaw⟩
  have he := (spin_test (h.conditions C) K hD).trans (h.original_spin C A hD)
  rw [evaluate_eq]
  exact (P.zero (h.conditions C).covariant X).trans
    (and_congr (original_residual C h A P.pos P.fits P.bump) he)

end SpinGap.Pilot.Criterion
