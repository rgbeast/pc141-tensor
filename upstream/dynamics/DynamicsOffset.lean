module

public import DynamicsDecay
public import DynamicsSplit

@[expose] public section

/-! An explicit half-period for each spatial frequency, independent of
mass and direction. The shell density is incorporated into the amplitude. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Dynamics
open Profile Last Last.Bochner
open Shell Fock Reconstruction
open Corr (SpaceTest)
open Flux (Ix)
variable {n : ℕ} {u v : Fock.State} {A B : Fock.Kernel} {m : ℝ}
    {f g : SpaceTest} {c : Label} {l r : Words Label}

variable {x : ℕ → H4} {p : H4}

def offset (p : H4) : Space3 := (Real.pi / ‖spatial p‖^2) • xyz p

lemma offset_bound (hp : 0 < ‖spatial p‖) : ‖offset p‖ ≤ Real.pi / ‖spatial p‖ := by
  have he : ‖xyz p‖ ≤ ‖spatial p‖ := by
    have h := norm_energy 0 (xyz p)
    simpa only [FreeScalar.energy,zero_pow (show 2 ≠ 0 by decide),zero_add,
      ← spatial_sq,Real.sqrt_sq (norm_nonneg _)] using! h
  rw [offset,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ Real.pi / ‖spatial p‖^2)).trans_eq ?_
  field_simp

lemma offset_small (ht : Tendsto (fun n => ‖spatial (x n)‖) atTop atTop) :
    Tendsto (fun n => offset (x n)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _)
    ((ht.eventually (eventually_gt_atTop 0)).mono fun _ => offset_bound)
    ((tendsto_const_nhds (x := Real.pi)).div_atTop ht)

lemma spatial_wave (m : ℝ) (hp : p 3 = 0) (k : Space3) :
    wave p (point m k) = Complex.exp (↑(Pairing.dot k (xyz p)) * Complex.I) := by
  simp [wave,PiLp.inner_apply,Fin.sum_univ_four,point,Pairing.dot,xyz,hp,mul_comm]


lemma offset_flip (m : ℝ) (ht : p 3 = 0) (hp : 0 < ‖spatial p‖) (k : Space3) :
    wave p (point m (k+offset p)) = -wave p (point m k) := by
  have he : Pairing.dot (k+offset p) (xyz p) = Pairing.dot k (xyz p) + Real.pi := by
    calc
      _ = Pairing.dot k (xyz p) + (Real.pi / ‖spatial p‖^2) * Spectrum.sq (xyz p) := by
        simp [Pairing.dot,offset,Spectrum.sq]
        ring
      _ = _ := by rw [← spatial_sq,div_mul_cancel₀ _ (pow_ne_zero _ hp.ne')]
  rw [spatial_wave m ht,spatial_wave m ht,he,Complex.ofReal_add,add_mul,Complex.exp_add,
    Complex.exp_pi_mul_I,mul_neg_one]

lemma shell_integral (hm : 0 < m) (a : Space3 → ℂ) :
    (∫ k, a k ∂σ m) = ∫ k, (Shell.weight m k : ℂ) * a k ∂dx := by
  refine (integral_withDensity_eq_integral_smul (weight_cont m).measurable.real_toNNReal a).trans ?_
  apply integral_congr_ae
  filter_upwards with k
  rw [NNReal.smul_def,Real.coe_toNNReal _ (Shell.weight_pos hm k).le,Complex.real_smul]

lemma shell_integrable (hm : 0 < m) {a : Space3 → ℂ} (hi : Integrable a (σ m)) :
    Integrable (fun k => (Shell.weight m k : ℂ) * a k) dx := by
  have h := (integrable_withDensity_iff_integrable_smul
    (μ := dx) (weight_cont m).measurable.real_toNNReal).mp hi
  simpa only [NNReal.smul_def,Real.coe_toNNReal _ (Shell.weight_pos hm _).le,Complex.real_smul] using! h

local instance dxHaar : dx.IsAddHaarMeasure := inferInstance

theorem one_decay (hm : 0 < m) {a : Space3 → ℂ} (ha : Rapid a)
    (he : ∀ n, x n 3 = 0) (ht : Tendsto (fun n => ‖spatial (x n)‖) atTop atTop) :
    Tendsto (fun n => ∫ k, wave (x n) (point m k) * a k ∂σ m) atTop (𝓝 0) := by
  have hd := vanishing (e := fun n k => wave (x n) (point m k))
    ((Complex.continuous_ofReal.comp (weight_cont m)).mul ha.cont)
    (shell_integrable hm (ha.integrable _)) (offset_small ht)
    (fun n => (wave_fixed _).comp (point_cont m)) (fun n k => wave_norm _ _)
    ((ht.eventually (eventually_gt_atTop 0)).mono fun n h => offset_flip m (he n) h)
  apply hd.congr'
  filter_upwards with n
  rw [shell_integral hm]
  apply integral_congr_ae
  exact ae_of_all _ fun k => mul_left_comm _ _ _

end SpinGap.Pilot.Dynamics
