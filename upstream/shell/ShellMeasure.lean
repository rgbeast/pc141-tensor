module

public import ShellPoint

@[expose] public section

/-! The positive scalar mass-shell measure in spatial coordinates.
The Fourier convention puts the factor (2π)⁻³ in this measure. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Shell
open Profile Last Last.Bochner
open Spectrum Pairing FreeScalar
open Flux (Ix)
open Polarization (mass2 mass2_eq)
variable {m b : ℝ}

def unitWeight : ℝ := ((2*Real.pi)^3)⁻¹
lemma unit_pos : 0 < unitWeight := by unfold unitWeight; positivity

def weight (m : ℝ) (k : Space3) :=
  if 0 < m then unitWeight / (2 * energy m k) else 0

def shell (m : ℝ) : Measure Space3 :=
  dx.withDensity (fun k => ENNReal.ofReal (weight m k))

lemma weight_formula (hm : 0 < m) (k : Space3) :
    weight m k = unitWeight / (2 * energy m k) := ite_eq_left hm

lemma weight_pos (hm : 0 < m) (k : Space3) : 0 < weight m k := by
  rw [weight_formula hm]
  exact div_pos unit_pos (mul_pos two_pos (hm.trans_le (energy_floor m k)))

lemma weight_cont (m : ℝ) : Continuous (weight m) := by
  by_cases hm : 0 < m
  · simp_rw [show weight m = fun k => unitWeight / (2 * energy m k)
      from funext (weight_formula hm)]
    exact continuous_const.div (continuous_const.mul (energy_cont m)) fun k =>
      (mul_pos two_pos (hm.trans_le (energy_floor m k))).ne'
  · rw [show weight m = fun _ => 0 from funext fun k => ite_eq_right hm]
    exact continuous_const

lemma shell_bound (m : ℝ) : shell m ≤ (Real.toNNReal (unitWeight / (2*m))) • dx := by
  change _ ≤ (↑(Real.toNNReal (unitWeight / (2*m))) : ℝ≥0∞) • dx
  rw [ENNReal.coe_nnreal_eq,← withDensity_const]
  apply withDensity_mono
  filter_upwards with k
  by_cases hm : 0 < m
  · apply ENNReal.ofReal_le_ofReal
    rw [weight_formula hm,Real.coe_toNNReal _ (div_pos unit_pos (mul_pos two_pos hm)).le]
    exact div_le_div_of_nonneg_left unit_pos.le (mul_pos two_pos hm)
      (mul_le_mul_of_nonneg_left (energy_floor m k) zero_le_two)
  · simp [weight,hm]

instance shell_local (m : ℝ) : IsLocallyFiniteMeasure (shell m) :=
  Measure.isLocallyFiniteMeasure_of_le (shell_bound m)

local instance dxHaar : dx.IsAddHaarMeasure := inferInstance

instance shell_growth (m : ℝ) : (shell m).HasTemperateGrowth :=
  ⟨⟨dx.integrablePower,(Measure.integrable_pow_neg_integrablePower dx).smul_measure_nnreal.mono_measure
    (shell_bound m)⟩⟩

theorem shell_open (hm : 0 < m) {U : Set Space3} (hu : IsOpen U) (hne : U.Nonempty) :
    shell m U ≠ 0 := by
  rw [ne_eq,shell,withDensity_apply _ hu.measurableSet,setLIntegral_eq_zero_iff hu.measurableSet
    (weight_cont m).measurable.ennreal_ofReal,ae_iff]
  intro hz
  apply (hu.measure_pos dx hne).ne'
  apply measure_mono_null _ hz
  intro k hk h
  exact (ENNReal.ofReal_pos.mpr (weight_pos hm k)).ne' (h hk)

end SpinGap.Pilot.Shell
