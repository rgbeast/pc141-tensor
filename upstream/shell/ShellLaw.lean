module

public import ShellPoint

@[expose] public section

/-! Scalar laws on the one-particle shell and the pair continuum.
The second law needs no lower bound on its weight at the edge. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Shell
open Profile Last Last.Bochner
open Spectrum Pairing FreeScalar
open Flux (Ix)
open Polarization (mass2 mass2_eq)
variable {m b : ℝ}
open Reconstruction Wightman Wightman.FieldsOn
open Reeh Criterion Reconstruction.Functionals
open Corr (SpaceTest)
variable {L : Type} [AddCommGroup L] [Module ℂ L] {W : Functionals L}
    {R : Labels L} {T : Ix → Ix → L} {p : Words L} {J : Finset L}
    {Tag : Type} {rank : Tag → ℕ}

def AtRest (μ : Measure Space3) :=
  ∀ U : Set Space3, IsOpen U → (0 : Space3) ∈ U → μ U ≠ 0

def Particle (W : Functionals L) (m : ℝ) (p : Words L) : Prop :=
  ∃ μ : Measure Space3, IsFiniteMeasure μ ∧ AtRest μ ∧
    W.coefficient p p = charFun (μ.map (point m))

def Pairs (W : Functionals L) (m : ℝ) (T : Ix → Ix → L) : Prop :=
  ∃ ν : Measure Pair, IsFiniteMeasure ν ∧
    probeCoefficient W.W shiftTest T = charFun (ν.map (two m))

lemma energy_cut (hm : 0 < m) {μ : Measure Space3} (hr : AtRest μ) (b : ℝ) :
    (μ.map (point m)) (energyWindow b) = 0 ↔ b ≤ m := by
  rw [Measure.map_apply (point_cont m).measurable (energyWindow_open b).measurableSet]
  constructor
  · intro hz
    by_contra! hb
    apply hr _ ((energyWindow_open b).preimage (point_cont m)) _ hz
    change energy m 0 ∈ Ioo 0 b
    rw [energy_zero hm]
    exact ⟨hm,hb⟩
  · intro hb
    apply measure_mono_null _ (measure_empty : μ ∅ = 0)
    intro k hk
    exact ((not_lt.mpr (hb.trans (energy_floor m k))) hk.2).elim

lemma pair_cut (hm : 0 < m) (ν : Measure Pair) :
    (ν.map (two m)) (spinWindow (2*m)) = 0 := by
  rw [Measure.map_apply (two_cont m).measurable (spinWindow_open _).measurableSet]
  apply measure_mono_null _ (measure_empty : ν ∅ = 0)
  intro x hx
  exact (not_lt.mpr (pair_floor hm x) hx.2).elim

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {u : E} {ρ : Measure H4} [IsFiniteMeasure ρ]

lemma law_zero (h : Regular M u) (he : Law M u ρ) {S : Set H4} (hs : IsOpen S) :
    SpectralZero (fun x => ⟪u,M.shift x u⟫_ℂ) S ↔ ρ S = 0 := by
  rw [h.spectral_zero_iff hs,he.unique h.bochner]

theorem Particle.cut (e : Particle W m p) (h : W.Covariant R) (hm : 0 < m) (b : ℝ) :
    SpectralZero (W.coefficient p p) (energyWindow b) ↔ b ≤ m := by
  obtain ⟨μ,hμ,hr,he⟩ := e
  let V := W.space.vectors
  rw [← V.coefficient h] at he ⊢
  exact (law_zero (orbit_regular V h (V.ket p))
    (congrFun he.symm) (energyWindow_open b)).trans (energy_cut hm hr b)

theorem Pairs.threshold (e : Pairs W m T) (h : W.Covariant R) (hm : 0 < m)
    (hr : ∀ i j, W.A (T i j) = T i j) : ScalarThreshold W.W shiftTest T (2*m) := by
  obtain ⟨ν,hν,he⟩ := e
  let V := W.space.vectors
  unfold ScalarThreshold
  rw [as_pair V h hr] at he ⊢
  exact (law_zero (orbit_regular V h (probeVector V T))
    (congrFun he.symm) (spinWindow_open _)).mpr (pair_cut hm ν)

end SpinGap.Pilot.Shell
