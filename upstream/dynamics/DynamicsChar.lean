module

public import DynamicsPhase

@[expose] public section

/-! Distributional support of characteristic functions of arbitrary
finite positive measures. This calculation uses no representation on states. -/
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

variable {μ : Measure H4} [IsFiniteMeasure μ] {S : Set H4}

lemma modes_integrable (μ : Measure H4) [IsFiniteMeasure μ] (f : Test) :
    Integrable (fun z : H4 × H4 => transform f z.1 * mode z.1 z.2) (volume.prod μ) := by
  apply ((transform f).integrable.norm.mul_prod (integrable_const (μ := μ) (1:ℝ))).mono'
  · exact (((transform f).continuous.comp continuous_fst).mul mode_cont).aestronglyMeasurable
  · filter_upwards with z
    simp only [norm_mul,mode_norm,le_refl]

lemma char_integrable (μ : Measure H4) [IsFiniteMeasure μ] (f : Test) :
    Integrable (fun x => transform f x * charFun μ (scale x)) := by
  have h := (modes_integrable μ f).integral_prod_left
  simpa only [integral_const_mul,← wave_mode,scale,charFun,wave] using! h

theorem read_char (μ : Measure H4) [IsFiniteMeasure μ] (f : Test) :
    (∫ x, transform f x * charFun μ (scale x)) = ∫ p, f p ∂μ := by
  have hi : Integrable (uncurry (fun x p => transform f x * mode x p)) (volume.prod μ) :=
    modes_integrable μ f
  calc
    _ = ∫ x, ∫ p, transform f x * mode x p ∂μ := by
      simp only [integral_const_mul,← wave_mode,scale,charFun,wave]
    _ = ∫ p, (∫ x, transform f x * mode x p) ∂μ := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with p
      simp only [mul_comm (transform f _),← Bochner.inverse]

lemma char_zero (hz : μ S = 0) : SpectralZero (charFun μ) S := by
  intro f _ ht
  rw [read_char]
  apply integral_eq_zero_of_ae
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with p hp
  exact image_eq_zero_of_notMem_tsupport (fun hv => hp (ht hv))

theorem char_zero_iff (hs : IsOpen S) : SpectralZero (charFun μ) S ↔ μ S = 0 := by
  refine ⟨fun hz => ?_,char_zero⟩
  rw [hs.measure_eq_iSup_isCompact μ]
  apply le_antisymm _ bot_le
  refine iSup_le fun K => iSup_le fun hk => iSup_le fun hc => ?_
  obtain ⟨a,ha,ht⟩ := compact_in_open hc hs hk
  have he := hz _ (complex_support a) ht
  rw [read_char] at he
  have hr : (∫ p, a p ∂μ) = 0 := by
    apply Complex.ofReal_eq_zero.mp
    exact (integral_ofReal (𝕜 := ℂ) (μ := μ) (f := fun p => a p)).symm.trans he
  have h₀ := (integral_eq_zero_iff_of_nonneg (show 0 ≤ a.1 from ha.1)
    (a.cont.integrable_of_hasCompactSupport a.compact)).mp hr
  suffices μ K = 0 from this.le
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [h₀] with p hp
  exact fun h => (not_le.mpr (zero_lt_one : (0:ℝ) < 1)) ((ha.2 p h).trans_eq hp)

end SpinGap.Pilot.Dynamics
