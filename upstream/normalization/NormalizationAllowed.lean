module

public import NormalizationTheory

@[expose] public section

/-! The simultaneous support bound in all normalized theories passing the
threshold test. It includes the isolated vacuum at the origin. -/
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

variable {S U : Set H4} {X : Theory} {b : ℝ} {w : H4}

def allowed (D : ℝ) := {p : H4 | p = 0 ∨ (0 ≤ p 3 ∧ (D/2)^2 ≤ Last.square p)}

theorem allowed_closed (D : ℝ) : IsClosed (allowed D) :=
  isClosed_singleton.union ((isClosed_le continuous_const
    (show Continuous (fun p : H4 => p 3) by fun_prop)).inter
      (isClosed_le continuous_const square_continuous))

namespace Theory

def system (X : Theory) : Last.Data X.W.Hilbert := Functionals.physical X.conditions

lemma silent_iff (X : Theory) (hs : IsOpen S) :
    X.Silent S ↔ X.system.J.projection S = 0 := by
  let V := X.W.space.vectors
  let t := V.tests X.conditions
  change (∀ l, SpectralZero (X.W.coefficient l l) S) ↔ t.scalar.P S = 0
  rw [t.excluded hs]
  simp_rw [V.coefficient X.conditions.covariant]

lemma projection (hD : 0 < D) (ht : X.Passes D) (hs : IsOpen S)
    (hd : Disjoint S (allowed D)) : X.system.J.projection S = 0 := by
  let V := X.W.space.vectors
  let t := V.tests X.conditions
  have hm : t.scalar.P (lowMass (D/2)) = 0 :=
    (Functionals.operator_gap X.conditions X.fields X.stress X.span X.charge hD ht).1
  have hf : t.scalar.P futureSetᶜ = 0 := X.system.positiveEnergy
  have hsub : S ⊆ futureSetᶜ ∪ lowMass (D/2) := by
    intro p hp
    have hn := Set.disjoint_left.mp hd hp
    by_cases hp' : p ∈ futureSet
    · exact Or.inr ⟨fun he => hn (Or.inl he),
        lt_of_not_ge (fun h => hn (Or.inr ⟨((mem_future _).mp hp').1,h⟩))⟩
    exact Or.inl hp'
  change t.scalar.P S = 0
  apply ContinuousLinearMap.ext
  intro u
  change t.scalar.P S u = 0
  rw [← t.absent hs,t.vanishing hs]
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · rw [← t.vanishing future_closed.isOpen_compl,t.absent future_closed.isOpen_compl,hf]
    rfl
  · rw [← t.vanishing (lowMass_open _),t.absent (lowMass_open _),hm]
    rfl

theorem bound (hD : 0 < D) (ht : X.Passes D) : X.support ⊆ allowed D := by
  intro p hp
  by_contra hn
  have hs := (allowed_closed D).isOpen_compl
  exact hp _ hs hn ((X.silent_iff hs).mpr (projection hD ht hs disjoint_compl_left))

end Theory

end SpinGap.Pilot.Normalization
