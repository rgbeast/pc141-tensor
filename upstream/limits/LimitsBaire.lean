module

public import CriterionMain
public import TensorWightman.UniformSchwartz

@[expose] public section

/-! A convergent sequence is pointwise bounded. The general Schwartz
uniform boundedness theorem supplies a continuous seminorm for the family. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Limits
open Profile Last Last.Bochner
open Corr (SpaceTest)
variable {F : ℕ → SpaceTest →L[ℂ] ℂ} {f : SpaceTest → ℂ}
    (h : ∀ g, Tendsto (fun n => F n g) atTop (𝓝 (f g)))
include h

theorem bounded :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ g in 𝓝 (0 : SpaceTest), ∀ n, ‖F n g‖ ≤ C := by
  obtain ⟨p,hp,hF⟩ := TensorWightman.QFT.Schwartz.test_bound F fun g => by
    obtain ⟨C,hC⟩ := (h g).norm.bddAbove_range
    exact ⟨C, fun n => hC (mem_range_self n)⟩
  refine ⟨1,one_pos,?_⟩
  filter_upwards [hp.continuousAt.eventually (gt_mem_nhds
    (show p 0 < 1 by rw [map_zero]; exact zero_lt_one))] with g hg
  exact fun n => (hF g n).trans hg.le

theorem uniform_at_zero {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ g in 𝓝 (0:SpaceTest), ∀ n, ‖F n g‖ ≤ ε := by
  obtain ⟨C,hC,hg⟩ := bounded h
  let c : ℂ := ↑(C/ε)
  have ht : Tendsto (fun g : SpaceTest => c • g) (𝓝 0) (𝓝 0) := by
    simpa using! (tendsto_const_nhds (x := c)).smul (tendsto_id (x := 𝓝 (0:SpaceTest)))
  filter_upwards [ht.eventually hg] with g ha
  intro n
  have hb := ha n
  rw [_root_.map_smul,norm_smul,show ‖c‖ = C/ε by
    rw [show c = ↑(C/ε) from rfl,Complex.norm_real,Real.norm_of_nonneg (by positivity)]] at hb
  apply le_of_mul_le_mul_left _ (show 0 < C/ε by positivity)
  rwa [div_mul_cancel₀ _ he.ne']

theorem continuous_limit : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro p
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have ht : Tendsto (fun g => g-p) (𝓝 p) (𝓝 0) := by
    simpa using! (tendsto_id (x := 𝓝 p)).sub (tendsto_const_nhds (x := p))
  filter_upwards [ht.eventually (uniform_at_zero h (half_pos he))] with g hg
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply le_of_tendsto ((h g).sub (h p)).norm
  exact Eventually.of_forall fun n => by simpa only [map_sub] using! hg n

end SpinGap.Pilot.Limits
