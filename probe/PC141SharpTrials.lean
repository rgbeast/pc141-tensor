module

public import PC141TwoPoint
public import PC141FreeFinite

@[expose] public section

/-!
# Sharp tests on two one-point windows

For the massive scalar stress tensor the assertion that the spin cut
is at least δ can be tested using only the four ordered pairings of
T12 and T02. Above the true edge, a finite set of these readings
excludes every comparison theory in the proposed bounded class.
-/

set_option autoImplicit false
noncomputable section
open Function Set Filter Topology
open TensorWightman TensorWightman.QFT
open TensorWightman.QFT.Reconstruction TensorWightman.QFT.JointVacuum
open TensorWightman.QFT.ComponentData TensorWightman.QFT.ComponentData.FiniteTests
open SpinGap.Pilot.Covariance (ranks)

namespace PC141.Tensor.Free
open EuclideanStates
open StressPair (Point values exactData Cap Approachable)
open Constraints (Models Feasible unknowns fill finite_failure)

variable {m δ : ℝ}

theorem stress_trials (hm : 0 < m) (V : Windows (Fields.Index ranks)) (δ : ℝ) :
    Scalar.Trials rank δ (exactData (values (ht := rank) (V := V) (distributions hm))) ↔
      0 < δ ∧ δ ≤ 2*m := by
  rw [StressPair.trials_iff (axioms hm) (low hm)]
  exact and_congr_right (edge hm δ)

theorem stress_rational (hm : 0 < m) (V : Windows (Fields.Index ranks)) (hδ : 0 < δ) :
    ∃ Q ⊆ (Scalar.Law rank δ ∪
      exactData (values (ht := rank) (V := V) (distributions hm)) : Set (FiniteTests.Test ranks)),
      Q.Countable ∧ (RationalChecks Q ↔ δ ≤ 2*m) := by
  obtain ⟨Q,hq,hc,he⟩ := StressPair.rational_iff (axioms hm) (low hm) V hδ
  exact ⟨Q,hq,hc,he.trans (edge hm δ hδ)⟩

theorem stress_approximation (hm : 0 < m) (V : Windows (Fields.Index ranks)) (hδ : 0 < δ) :
    (∃ C, Approachable rank (distributions hm) V δ C) ↔ δ ≤ 2*m :=
  (StressPair.threshold_iff rank (axioms hm) V δ).symm.trans (edge hm δ hδ)

/-- The order of the quantifiers is important. First fix a diagonal
envelope. Then a single positive tolerance and finitely many readings
work for every competing Wightman theory under that envelope. -/
theorem stress_separation (hm : 0 < m) (hδ : 2*m < δ) (V : Windows (Fields.Index ranks))
    (C : Bool → Corr.SpaceTest → ℝ) :
    ∃ s : Finset (Point rank V), ∃ ε : ℝ, 0 < ε ∧
      ∀ g : Point rank V → ℂ, (∀ p ∈ s, dist (g p) (values (distributions hm) p) ≤ ε) →
        ∀ B : Kernels ranks, WightmanAxioms B → Cap rank B C → Threshold rank B δ →
          ∃ p ∈ s, ε < dist (values B p) (g p) := by
  have hp : 0 < δ := lt_trans (by positivity) hδ
  exact StressPair.robust_separation (axioms hm)
    (fun h => not_le.mpr hδ ((edge hm δ hp).mp h)) V C

/-- Above twice the mass, every proposed full envelope and cluster
schedule also fails on some finite set of scalar clauses. -/
theorem stress_infeasible (hm : 0 < m) (hδ : 2*m < δ) (V : Windows (Fields.Index ranks))
    (B : Envelope ranks) (K : Schedule ranks) :
    let P : Set (FiniteTests.Test ranks) := Scalar.Law rank δ ∪
      exactData (values (ht := rank) (V := V) (distributions hm))
    ∃ s : Finset (Checks B (Clusters K ∪ P)), ∃ ε : ℝ, 0 < ε ∧
      ∀ a : ↥(unknowns s) → ℂ, (∀ x, ‖a x‖ ≤ radius B x.val) →
        ∃ c ∈ s, ε ≤ c.val.error (fill _ a) := by
  intro P
  apply finite_failure
  intro h
  have hp : 0 < δ := lt_trans (by positivity) hδ
  exact not_le.mpr hδ ((stress_trials hm V δ).mp ⟨hp,B,K,h⟩).2

/-- For two stress components the threshold is identified. Recovering
the exact physical edge here uses the larger set of five degree pairs,
which includes the scalar two-point function. -/
theorem balanced_saturation (hm : 0 < m) (V : Windows (Fields.Index ranks))
    {B : Kernels ranks} {M : Model (Space ranks)} (hb : Represents B M)
    (he : ∀ p : Reading V (Balanced 4), reading (distributions hm) p = reading B p) :
    Excited B ∧ Gap M (2*m) ∧ bounds M = Iic m ∧
      physicalSpectrum M = {z | z.im = 0 ∧ m ≤ z.re} ∧ probeMass rank B = Ici (2*m) := by
  have eq : SameThrough (distributions hm) B 4 :=
    determine (axioms hm).kinematics hb.axioms.kinematics (funext he) rfl (balanced_covers 4)
  exact ⟨low_excited eq,low_saturation eq hb⟩

end PC141.Tensor.Free
