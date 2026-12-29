module

public import LawGap
public import TensorWightman.Reconstruction
public import TensorWightman.MassBand

@[expose] public section

/-! Open spectral gaps can be tested on mixed coefficients without
any measure data. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v : E} {S T : Set H4}
open Bochner

lemma Law.mixed_zero [IsFiniteMeasure μ] (h : Law M u μ) (hz : μ S = 0) (v : E) :
    SpectralZero (fun x => ⟪u,M.shift x v⟫_ℂ) S :=
  TensorWightman.QFT.Last.Law.mixed_zero h hz v

theorem VacuumTests.mixed {I : Type} {o : Vacuum.State E} {a : I → E}
    (t : VacuumTests M o a) (hs : IsOpen S) :
    t.data.J.projection S = 0 ↔ ∀ u v : E, SpectralZero (fun x => ⟪u,M.shift x v⟫_ℂ) S := by
  constructor
  · intro hp u v
    apply (t.scalar.law u).mixed_zero _ v
    rw [← t.vanishing hs,t.absent hs]
    exact DFunLike.congr_fun (show t.scalar.P S = 0 from hp) u
  · intro hc
    exact (t.excluded hs).mpr (fun i => hc (a i) (a i))

end SpinGap.Pilot.Last

open MeasureTheory Set Filter Topology Function
open scoped Real InnerProductSpace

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

def energyWindow (m : ℝ) := TensorWightman.QFT.Last.energyBand m

lemma energyWindow_open (m : ℝ) : IsOpen (energyWindow m) :=
  TensorWightman.QFT.Last.energy_open m

theorem scalar_mixed_exclusion (C : B.Components r)
    (hg : Submodule.span ℂ G = ⊤)
    (h : ∀ b ∈ G, ScalarCharge B.vacuumWord (Z.T 0 0) b)
    (hD : 0 < D) (hσ : ScalarThreshold B.vacuumWord B.translated Z.T D) (u v : E) :
    SpectralZero (fun x => ⟪u,U.shift x v⟫_ℂ) (lowMass (D/2)) ∧
    SpectralZero (fun x => ⟪u,U.shift x v⟫_ℂ) (energyWindow (D/2)) := by
  obtain ⟨hm,he,_⟩ := theorem_one_scalar C hg h hD hσ
  exact ⟨(t.mixed (lowMass_open _)).mp hm u v,(t.mixed (energyWindow_open _)).mp he u v⟩

end SpinGap.Pilot.Wightman.FieldsOn
