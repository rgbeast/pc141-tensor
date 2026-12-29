module

public import LawMixed

@[expose] public section

/-! Both spectral edges recovered from scalar distributions. The
interval tests also cover spectra with no isolated first point. -/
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

/-- Support of the invariant mass in a single two-component probe. -/
def probeSupport (W : List (L × SpaceTest) → ℂ) (shift : H4 → SpaceTest → SpaceTest)
    (T : Ix → Ix → L) : Set ℝ :=
  {q | ∀ b : ℝ, 0 < b →
    ¬SpectralZero (probeCoefficient W shift T) (invariantMass ⁻¹' Ioo (q-b) (q+b))}

theorem probe_support (Z : B.CompactStress) :
    probeSupport B.vacuumWord B.translated Z.T = massSupport Z.massLaw := by
  have hc : Continuous invariantMass := by
    rw [mass_original]
    exact KL.mass_continuous.comp Last.mom.continuous
  ext q
  refine forall_congr' fun b => forall_congr' fun _ => not_congr ?_
  rw [Z.probe_coefficient,CompactStress.massLaw,
    Measure.map_apply measurable_mass measurableSet_Ioo]
  exact t.vanishing (isOpen_Ioo.preimage hc) _

def energyTests (c : I → H4 → ℂ) : Set ℝ :=
  {b | ∀ i, SpectralZero (c i) (energyWindow b)}

theorem energy_tests (Z : B.CompactStress) {u : E} (hu : ⟪o.Ω,u⟫_ℂ = 0) (hn : u ≠ 0) :
    energyTests (fun i x => ⟪a i,U.shift x (a i)⟫_ℂ) = Iic Z.tensor.input.R.gap := by
  have he : Z.tensor.input.R.states.Nonempty := Resolution.excited Z.tensor.input.vacuum.unique hu hn
  ext b
  change (∀ i, SpectralZero (fun x => ⟪a i,U.shift x (a i)⟫_ℂ) (energyWindow b)) ↔
    b ≤ Z.tensor.input.R.gap
  rw [← t.excluded (energyWindow_open b),← Z.tensor.input.R.projections.empty he,
    Z.tensor.input.projection]
  rfl

/-- Both interval endpoints are intrinsic to scalar vacuum functions.
The energy test family need only generate a dense subspace. -/
theorem inequality_two_scalar (C : B.Components r)
    (hg : Submodule.span ℂ G = ⊤)
    (h : ∀ b ∈ G, ScalarCharge B.vacuumWord (Z.T 0 0) b)
    (hh : Generates t.data H) {u : E} (hu : ⟪o.Ω,u⟫_ℂ = 0) (hn : u ≠ 0) :
    ∃ m Δ : ℝ, energyTests (fun i x => ⟪a i,U.shift x (a i)⟫_ℂ) = Iic m ∧
      IsLeast (Complex.re '' reducedSpectrum H o) m ∧
      reducedSpectrum H o = {z | z.im = 0 ∧ m ≤ z.re} ∧
      IsLeast (probeSupport B.vacuumWord B.translated Z.T) Δ ∧
      (∀ b : ℝ, 0 < b → (ScalarThreshold B.vacuumWord B.translated Z.T b ↔ b ≤ Δ)) ∧
      0 ≤ m ∧ m ≤ Δ ∧ Δ ≤ 2*m ∧ (0 < m ↔ 0 < Δ) ∧ Z.probe ≠ 0 ∧
      Tendsto (fun s => -Real.log (Z.tensor.signal s) / s) atTop (𝓝 Δ) := by
  have : Nontrivial E := ⟨u,0,hn⟩
  let A := Z.tensor
  let T := Multiplet.Ward.theory (Multiplet.EquationOne.ward (proposition_one_b_vacuum C hg h)) C.span (neg_ne_zero.mpr one_ne_zero)
  have he : A.input.R.states.Nonempty := Resolution.excited A.input.vacuum.unique hu hn
  obtain ⟨hσ,hΔ,hlo,hhi,hiff⟩ := T.two_sided he
  have hv : A.shear ≠ 0 := by
    intro hzero
    have hz := (A.single (B := Set.univ) MeasurableSet.univ).mpr (by rw [hzero,map_zero])
    apply hσ
    apply Measure.measure_univ_eq_zero.mp
    rw [A.law.mass_zero MeasurableSet.univ,preimage_univ]
    exact hz
  rw [← Generator.identify A.input.diagonal hh,probe_support Z,Z.support,Z.tensor.support]
  refine ⟨A.input.R.gap,A.input.R.spinEdge,energy_tests Z hu hn,(T.hamiltonian_bottom he).2,
    (T.full_spectra he zero_lt_one).1,hΔ,?_,A.input.R.gap_nonneg he,hlo,hhi,hiff,hv,A.log_rate hv⟩
  intro b hb
  rw [threshold_iff Z hb,Z.threshold measurableSet_Ioo]
  exact T.mass_cut he hb.le

end SpinGap.Pilot.Wightman.FieldsOn
