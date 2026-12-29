module

public import ReconExcited

@[expose] public section

/-! The main implication on a cyclic realization of the scalar
functional. The data of this realization can be constructed from
positivity, with no representation given in advance. -/
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Reconstruction
open Profile Last Last.Bochner Wightman
open Corr (SpaceTest)

variable {L : Type} [AddCommGroup L] [Module ℂ L]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {W : Functionals L} (V : Cyclic W.kernel E)
    {R : Labels L} {Tag : Type} {r : Tag → ℕ}
open Flux (Ix)
open Null (U entry)
open Fields (Index basis realBoost)

open Wightman.FieldsOn Diagonal
variable {G : Set L} {D : ℝ}

namespace Cyclic
variable [CompleteSpace E] (h : Conditions W R) (C : Components W R r) (A : TensorData W R)

lemma charge (hq : ∀ i ∈ G, ScalarCharge W.W (A.T 0 0) i) :
    ∀ i ∈ G, ScalarCharge (V.fields h).vacuumWord ((V.stress h A).T 0 0) i := by
  rw [V.vacuum_words]
  exact hq

lemma threshold :
    ScalarThreshold W.W shiftTest A.T D ↔
      ScalarThreshold (V.fields h).vacuumWord (V.fields h).translated (V.stress h A).T D := by
  rw [V.vacuum_words,V.translations]
  rfl

lemma threshold_spin_iff (hD : 0 < D) :
    ScalarThreshold W.W shiftTest A.T D ↔
      (V.stress h A).tensor.spin.map KL.mass (Ioo 0 D) = 0 :=
  (V.threshold h A).trans (threshold_spin (t := V.tests h) (V.stress h A) hD)

/-- Proposition 1b, including the sign of the Ward constant. -/
theorem proposition_one_b (hg : Submodule.span ℂ G = ⊤)
    (hq : ∀ i ∈ G, ScalarCharge W.W (A.T 0 0) i) :
    (V.components h C).family.EquationOne (V.stress h A).tensor (-1) :=
  proposition_one_b_vacuum (V.components h C) hg (V.charge h A hq)

include C in
/-- The stress two-point threshold implies the mass gap, the
Hamiltonian statement and the uniform heat bound at D/2. -/
theorem theorem_one (hg : Submodule.span ℂ G = ⊤)
    (hq : ∀ i ∈ G, ScalarCharge W.W (A.T 0 0) i)
    (hD : 0 < D) (ht : ScalarThreshold W.W shiftTest A.T D) :
    (V.data h).J.projection {p | p ≠ 0 ∧ Last.square p < (D/2)^2} = 0 ∧
    (V.data h).J.projection {p | p 3 ∈ Ioo 0 (D/2)} = 0 ∧
    (∃! H : E →ₗ.[ℂ] E, Generates (V.data h) H ∧ IsSelfAdjoint H ∧
      (∀ z ∈ reducedSpectrum H V.vacuum, z.im = 0 ∧ D/2 ≤ z.re)) ∧
    (∀ u : E, ⟪V.ket [],u⟫_ℂ = 0 → ∀ s : ℝ, 0 ≤ s →
      ‖System.heatOp (V.data h) s u‖ ≤ Real.exp (-(D/2*s)) * ‖u‖) :=
  theorem_one_scalar (t := V.tests h) (Z := V.stress h A) (V.components h C) hg
    (V.charge h A hq) hD ((V.threshold h A).mp ht)

include V h C in
theorem word_gap (hg : Submodule.span ℂ G = ⊤)
    (hq : ∀ i ∈ G, ScalarCharge W.W (A.T 0 0) i)
    (hD : 0 < D) (ht : ScalarThreshold W.W shiftTest A.T D) (l j : Words L) :
    SpectralZero (W.coefficient l j) (lowMass (D/2)) ∧
    SpectralZero (W.coefficient l j) (energyWindow (D/2)) := by
  rw [← V.coefficient_eq h l j]
  exact scalar_mixed_exclusion (t := V.tests h) (Z := V.stress h A) (V.components h C) hg
    (V.charge h A hq) hD ((V.threshold h A).mp ht) (V.ket l) (V.ket j)

end Cyclic

end SpinGap.Pilot.Reconstruction
