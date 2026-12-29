module

public import LawProbe
public import TensorWightman.MassBand

@[expose] public section

/-! Stage I with a distributional spectrum condition and a scalar
two-point threshold. The joint measure is constructed from the
translation action, using continuity on a total family. -/
open MeasureTheory Set Filter Topology Function
open scoped Real InnerProductSpace
noncomputable section
namespace SpinGap.Pilot.Wightman.FieldsOn
open Profile Tube
open Last Last.Bochner
open Corr (SpaceTest)
open Flux (Ix)
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {d : Last.Data E}
    {F : FieldsOn d L} {A : F.CompactStress} {Tag : Type} {r : Tag → ℕ}
open Diagonal
variable {I : Type} {U : Motion E} {o : Vacuum.State E} {a : I → E}
    {t : VacuumTests U o a} {B : FieldsOn t.data L} {Z : B.CompactStress}
    {G : Set L} {D : ℝ} {H : E →ₗ.[ℂ] E}

def spinWindow (D : ℝ) := {p : H4 | 0 < Last.square p ∧ Last.square p < D^2}

def lowMass (m : ℝ) := TensorWightman.QFT.Last.massBand m

lemma square_continuous : Continuous Last.square :=
  TensorWightman.QFT.Last.square_continuous

lemma spinWindow_open (D : ℝ) : IsOpen (spinWindow D) :=
  (isOpen_lt continuous_const square_continuous).inter (isOpen_lt square_continuous continuous_const)

lemma lowMass_open (m : ℝ) : IsOpen (lowMass m) :=
  TensorWightman.QFT.Last.mass_open m

/-- An assumption on the stress two-point functions alone. -/
def ScalarThreshold (W : List (L × SpaceTest) → ℂ) (shift : H4 → SpaceTest → SpaceTest)
    (T : Ix → Ix → L) (D : ℝ) :=
  SpectralZero (probeCoefficient W shift T) (spinWindow D)

theorem threshold_iff (Z : B.CompactStress) (hD : 0 < D) :
    ScalarThreshold B.vacuumWord B.translated Z.T D ↔ Z.massLaw (Ioo 0 D) = 0 := by
  rw [ScalarThreshold,Z.probe_coefficient,Z.project hD]
  exact t.absent (spinWindow_open D) _

theorem threshold_spin (Z : B.CompactStress) (hD : 0 < D) :
    ScalarThreshold B.vacuumWord B.translated Z.T D ↔
      Z.tensor.spin.map KL.mass (Ioo 0 D) = 0 :=
  (threshold_iff Z hD).trans (Z.null_iff measurableSet_Ioo)

theorem theorem_one_scalar (C : B.Components r)
    (hg : Submodule.span ℂ G = ⊤)
    (h : ∀ b ∈ G, ScalarCharge B.vacuumWord (Z.T 0 0) b)
    (hD : 0 < D) (hσ : ScalarThreshold B.vacuumWord B.translated Z.T D) :
    t.data.J.projection (lowMass (D/2)) = 0 ∧
    t.data.J.projection {p | p 3 ∈ Ioo 0 (D/2)} = 0 ∧
    (∃! H : E →ₗ.[ℂ] E, Generates t.data H ∧ IsSelfAdjoint H ∧
      (∀ z ∈ reducedSpectrum H o, z.im = 0 ∧ D/2 ≤ z.re)) ∧
    (∀ u : E, ⟪o.Ω,u⟫_ℂ = 0 → ∀ s : ℝ, 0 ≤ s →
      ‖System.heatOp t.data s u‖ ≤ Real.exp (-(D/2*s)) * ‖u‖) :=
  theorem_one_vacuum C hg h hD ((threshold_iff Z hD).mp hσ)

theorem scalar_exclusion (C : B.Components r)
    (hg : Submodule.span ℂ G = ⊤)
    (h : ∀ b ∈ G, ScalarCharge B.vacuumWord (Z.T 0 0) b)
    (hD : 0 < D) (hσ : ScalarThreshold B.vacuumWord B.translated Z.T D) (u : E) :
    SpectralZero (fun x => ⟪u,U.shift x u⟫_ℂ) (lowMass (D/2)) := by
  apply (t.absent (lowMass_open _) _).mpr
  have he : t.scalar.P (lowMass (D/2)) = 0 := (theorem_one_scalar C hg h hD hσ).1
  rw [he]
  rfl

end SpinGap.Pilot.Wightman.FieldsOn
