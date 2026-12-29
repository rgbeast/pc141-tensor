module

public import ChargeSlots
public import PilotLocality
public import TensorWightman.Polarization

@[expose] public section

/-! Fixing the central field at the origin after all other variables
have been smeared. A small real bump is enough. Fourier modulation is
applied to one Schwartz test on the full momentum space. -/
open MeasureTheory Set Filter Topology Function Metric
open scoped Real
noncomputable section
namespace SpinGap.Pilot.ChargeBoundary
open Residual Profile Tube Tensor Modulation
variable {n : ℕ}

export TensorWightman.QFT.ChargeBoundary
  (localBump center center_small center_compact center_real centered_limit)

def phase (i : Fin n) : H4 →L[ℝ] Form (Points n) :=
  ((ContinuousLinearMap.compL ℝ (Points n) Four ℂ).flip (fieldMom i)).comp (waves Corr.freq)

lemma pure_phase (i : Fin n) : Pure (phase i) :=
  fun v p => waves_re Corr.freq v (fieldMom i p)

def multiply (i : Fin n) (ψ : Corr.SpaceTest) (f : RawTest n) :=
  (Modulation.summable (pure_phase i) ψ f volume).test

lemma multiply_apply (i : Fin n) (ψ : Corr.SpaceTest) (f : RawTest n) (p : Points n) :
    multiply i ψ f p = Corr.forward ψ (fieldMom i p) * f p := by
  change (∫ v, (ψ v • shift (pure_phase i) f v) p) =
    transform false ψ (Corr.down (fieldMom i p)) * f p
  rw [← transform_apply,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with v
  rw [smul_apply,smul_eq_mul,mul_assoc]
  rfl

/-- The limit is taken only after the fixed test includes all other
insertions, including the charge. -/
theorem multiply_limit (i : Fin n) (D : Dist n) (f : RawTest n) :
    Tendsto (fun k => D (multiply i (center k) f)) atTop (𝓝 (D f)) := by
  have he : shift (pure_phase i) f 0 = f := by
    apply SchwartzMap.ext
    intro p
    change Complex.exp (phase i 0 p) * f p = _
    rw [map_zero,zero_apply,Complex.exp_zero,one_mul]
  have ht := centered_limit (D.continuous.comp (shift_continuous (pure_phase i) f))
  rw [Function.comp_apply,he] at ht
  apply ht.congr'
  filter_upwards with k
  rw [multiply,SchwartzIntegral.interchange]
  apply integral_congr_ae
  filter_upwards with v
  rw [_root_.map_smul,smul_eq_mul]
  rfl

end SpinGap.Pilot.ChargeBoundary
