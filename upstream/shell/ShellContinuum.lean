module

public import ShellProbe

@[expose] public section

/-! Every open interval meeting the pair continuum above threshold
has positive shear weight. No Ward or charge hypothesis enters this proof. -/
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
variable {B : L} {f g : SpaceTest} {i j : Ix}

lemma opposite (m r : ℝ) : restMass m (FreeScalar.pair r) = sumE m (FreeScalar.pair r) := by
  rw [restMass,mass2_eq]
  have he : total m (FreeScalar.pair r) 0 = sumE m (FreeScalar.pair r) := rfl
  rw [he]
  have hn : 0 ≤ sumE m (FreeScalar.pair r) := add_nonneg (energy_pos _ _) (energy_pos _ _)
  have h : ∀ i : Ix, i ≠ 0 → total m (FreeScalar.pair r) i = 0 := by
    intro i hi
    fin_cases i <;> simp_all [total,line,FreeScalar.pair]
  rw [h 1 (by decide),h 2 (by decide),h 3 (by decide)]
  simpa using! Real.sqrt_sq hn

theorem active_at (hm : 0 < m) {q : ℝ} (hq : 2*m < q) :
    ∃ x, restMass m x = q ∧ sumE m x = q ∧ amplitude m x ≠ 0 := by
  let r := Real.sqrt (((q/2)^2 - m^2)/2)
  have h : 0 < ((q/2)^2 - m^2)/2 := by nlinarith
  have hp : 0 < r := Real.sqrt_pos.mpr h
  have he : Real.sqrt (m^2 + 2*r^2) = q/2 := by
    rw [show r^2 = _ from Real.sq_sqrt h.le,show m^2 + 2 * (((q/2)^2 - m^2)/2) = (q/2)^2
      from by ring,Real.sqrt_sq (by linarith : 0 ≤ q/2)]
  refine ⟨FreeScalar.pair r,?_⟩
  rw [opposite,(FreeScalar.pair_values m r).1,amplitude_eq hm,(FreeScalar.pair_values m r).2,he]
  refine ⟨by ring,by ring,?_⟩
  have : 0 < q := by linarith
  exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
    (Complex.ofReal_ne_zero.mpr (mul_pos (mul_pos (by norm_num : (0:ℝ) < 4)
      (half_pos this)) (pow_pos hp 2)).ne'))
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)))

theorem weighted_open (hm : 0 < m) {U : Set Pair} (hu : IsOpen U) {x : Pair}
    (hx : x ∈ U) (ha : amplitude m x ≠ 0) : pairMeasure m U ≠ 0 := by
  have : (shell m).IsOpenPosMeasure := ⟨fun _ => shell_open hm⟩
  have hc := (amplitude_rapid m).cont
  rw [ne_eq,pairMeasure,weighted,withDensity_apply _ hu.measurableSet,
    setLIntegral_eq_zero_iff hu.measurableSet (hc.norm.fun_pow 2).measurable.ennreal_ofReal,ae_iff]
  intro hz
  apply (hu.inter (isOpen_ne_fun hc continuous_const)).measure_ne_zero
    ((shell m).prod (shell m)) ⟨x,hx,ha⟩
  apply measure_mono_null _ hz
  intro k hk h
  exact (ENNReal.ofReal_pos.mpr (pow_pos (norm_pos_iff.mpr hk.2) 2)).ne' (h hk.1)

lemma continuum (hm : 0 < m) {g : Pair → ℝ} (hg : Continuous g) (hl : ∀ x, 2*m ≤ g x)
    (hh : ∀ x, restMass m x ≤ g x ∧ g x ≤ sumE m x) :
    massSupport ((pairMeasure m).map g) = Ici (2*m) := by
  ext q
  constructor
  · intro h
    by_contra hn
    have he : q < 2*m := not_le.mp hn
    apply h _ (sub_pos.mpr he)
    rw [Measure.map_apply hg.measurable measurableSet_Ioo]
    apply measure_mono_null _ (measure_empty : pairMeasure m ∅ = 0)
    intro x hx
    have hx' : g x < q + (2*m-q) := hx.2
    exact (not_lt.mpr (hl x)) (by linarith)
  · intro hq b hb
    have hq' : 2*m ≤ q := hq
    obtain ⟨x,hx,he,ha⟩ := active_at hm (show 2*m < q+b/2 by linarith)
    rw [Measure.map_apply hg.measurable measurableSet_Ioo]
    apply weighted_open hm (isOpen_Ioo.preimage hg) _ ha
    exact ⟨by linarith [(hh x).1],by linarith [(hh x).2]⟩

theorem mass_continuum (hm : 0 < m) :
    massSupport ((pairMeasure m).map (restMass m)) = Ici (2*m) :=
  continuum hm (mass_cont m) (invariant_floor m) (fun _ => ⟨le_rfl,below_energy _ _⟩)

theorem energy_continuum (hm : 0 < m) :
    massSupport ((pairMeasure m).map (sumE m)) = Ici (2*m) :=
  continuum hm (sum_cont m) (fun x => (invariant_floor m x).trans (below_energy m x))
    (fun _ => ⟨below_energy _ _,le_rfl⟩)

end SpinGap.Pilot.Shell
