module

public import PilotCovariant
public import TensorWightman.Tests
public import TensorWightman.Polarization

@[expose] public section

/-! Physical Fourier conventions for actual spacetime tests.
The first coordinate here is time. All 2π factors are explicit. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Corr
open Profile
open Modulation (Test)
open Tensor (P1 only)
open Tube (RawTest)
open Fields (Index Args basis weight)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {I Tag : Type} {r : Tag → ℕ} {s : Spectral E}

open Tensor (transform Spacelike)
export TensorWightman.QFT.Corr
  (SpaceTest adj adj_apply adj_involutive freq forward fromMom left right forward_apply
   neg_character continuous_wave wave real_apply)

lemma forward_adj (φ : SpaceTest) (p : Four) :
    conj (forward (adj φ) p) = transform true φ (down p) := by
  rw [forward_apply,real_apply,← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  change conj (conj (φ x) * _) = φ x * character (-coords.symm x) p
  rw [map_mul,starRingEnd_self_apply,neg_character]

def kernelBump (n : ℕ) : ContDiffBump (0:H4) :=
  TensorWightman.QFT.ChargeBoundary.localBump n

def δ (n : ℕ) := TensorWightman.QFT.ChargeBoundary.center n

lemma δ_real (n : ℕ) : adj (δ n) = δ n := by
  ext x
  exact Complex.conj_ofReal _

lemma δ_small {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, ∀ y ∈ tsupport ((kernelBump n).normed volume), ‖y‖ < r := by
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hr)] with n hn
  intro y hy
  rw [ContDiffBump.tsupport_normed_eq,Metric.mem_closedBall,dist_zero_right] at hy
  exact lt_of_le_of_lt hy hn

lemma δ_bound (n : ℕ) (p : Four) : ‖forward (δ n) p‖ ≤ 1 := by
  let b := kernelBump n
  have h : Integrable (b.normed volume) (volume : Measure H4) :=
    (b.contDiff_normed (n := ⊤)).continuous.integrable_of_hasCompactSupport b.hasCompactSupport_normed
  rw [forward_apply,← b.integral_normed (μ := volume)]
  apply norm_integral_le_of_norm_le h
  filter_upwards with x
  rw [norm_mul,TensorWightman.QFT.PVM.Family.char_norm,mul_one]
  change ‖(↑(b.normed volume x) : ℂ)‖ ≤ _
  rw [Complex.norm_real,Real.norm_of_nonneg (b.nonneg_normed _)]

lemma δ_limit (p : Four) : Tendsto (fun n => forward (δ n) p) atTop (𝓝 1) := by
  have h := TensorWightman.QFT.ChargeBoundary.centered_limit (continuous_wave p)
  simpa only [forward_apply,δ,map_zero,
    show character 0 p = 1 from by simp [character,mink,Pairing.dot]] using h

export TensorWightman.QFT.Corr (Separated)

lemma spacelike_neg {v : H4} (h : Spacelike v) : Spacelike (-v) := by
  simpa [Spacelike,mink,Pairing.dot] using! h

export TensorWightman.QFT.Corr (open_space)

theorem δ_sep {φ : SpaceTest} (hc : HasCompactSupport ⇑φ)
    (h : ∀ v ∈ tsupport φ, Spacelike v) : ∀ᶠ n in atTop, Separated (δ n) φ := by
  obtain ⟨r,hr,hb⟩ := hc.exists_thickening_subset_open open_space (fun x hx => h x hx)
  filter_upwards [δ_small hr] with n hn
  intro x hx y hy
  rw [← neg_sub]
  apply spacelike_neg
  apply hb
  apply Metric.mem_thickening_iff.mpr
  refine ⟨y,hy,?_⟩
  rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
  exact hn x (Tensor.bump_support _ hx)

def Fourier (rev : Bool) : SpaceTest →L[ℂ] RawTest 1 :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (Tensor.frequency rev)).comp
    (FourierTransform.fourierCLE ℂ (SchwartzMap _ ℂ)).symm.toContinuousLinearMap

lemma Fourier_apply (rev : Bool) (φ : SpaceTest) : Fourier rev φ = transform rev φ := rfl

end SpinGap.Pilot.Corr
