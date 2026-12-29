module

public import NormalizationLaw

@[expose] public section

/-! The finite table attains the exact threshold, for every admissible
choice of the probes. There are seventeen basis labels before quotienting. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Normalization
open Profile Last Last.Bochner
open Shell Fock Reconstruction
open Corr (SpaceTest)
open Flux (Ix)
open Complex (I)
open Pairing (dot)
open FreeScalar (energy)
open FreeScalar (Pair)
variable {K : Pair → ℂ} {A : Fock.Kernel}
variable {m : ℝ} {i j : Ix} {k p : Space3} {x : H4} {n : ℕ}
open Wightman Causal Locality
open ChargeBoundary (Plateau NearZero)
open Reeh (Window response response_apply Inside)
open Dynamics (xyz)
variable {q : Window} {a : ℝ}
attribute [local instance] volumeSpace
variable {u v : Fock.State} {α β : Space3 → ℂ} {f g : SpaceTest} {l : Fock.Momenta}
open Wightman.FieldsOn
open Covariance (labels generators current multiplet)
open Diagonal
variable {D : ℝ} {B : Label} {J : Finset Label}

open Criterion (Probes Index questions)

theorem score (hm : 0 < m) (hD : 0 < D) (P : Probes D) (J : Finset Label) :
    Criterion.evaluate ((Fock.data m).W ∘ questions P (Fock.data m).A T J) = 0 ↔ D ≤ 2*m := by
  have h := Criterion.finite_criterion (J := J) P (Locality.conditions hm) (Covariance.current m)
  exact h.trans ((and_iff_right (normalized_any hm J)).trans (Dynamics.threshold hm hD))

theorem strict_score (hm : 0 < m) (hD : 2*m < D) (P : Probes D) (J : Finset Label) :
    0 < Criterion.evaluate ((Fock.data m).W ∘ questions P (Fock.data m).A T J) := by
  apply lt_of_le_of_ne
  · rw [Criterion.evaluate_eq]
    exact P.nonnegative (Covariance.covariance hm) (Covariance.current _) _
  exact fun h => hD.not_ge ((score hm ((mul_pos two_pos hm).trans hD) P J).mp h.symm)

lemma basis_injective : Function.Injective basis := by
  intro i j h
  by_contra hn
  have he := congrFun h j
  simp [basis,hn] at he

theorem generator_count : generators.card = 17 := by
  classical
  rw [Covariance.generators,Finset.card_image_of_injective _ basis_injective,
    Finset.card_univ]
  simp [Channel,Ix]

theorem entries : Fintype.card (Index generators) = 285 := by
  simp [Criterion.Index,generator_count,Ix]

end SpinGap.Pilot.Normalization
