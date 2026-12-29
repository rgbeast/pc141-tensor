module

public import PilotMatch

@[expose] public section

/-! Relate rapidity to boost vectors and use the action on both stress tensor legs. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Full
open Null
open Profile
open Flux (Ix)
open Modulation (Test)
open Fields (Index Args)
open Source (light light_meas)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {s : Spectral E} {I Tag : Type} {r : Tag → ℕ}
open Stress (System rank label)
open Lie (J K coord dir axis flow)
open Pairing (dot)

lemma direction (b : Space3) : ∃ d : Axis, ∃ a, d.param a = b := by
  let r := Real.sqrt (dot b b)
  have hr := Real.sq_sqrt (Mass.dot_sq b)
  change r^2 = dot b b at hr
  by_cases he : r = 0
  · have hb : b = 0 := by
      have hb : dot b b = 0 := by rw [← hr,he]; norm_num
      rw [dot] at hb
      ext <;> simp only [Prod.fst_zero,Prod.snd_zero] <;>
        nlinarith [sq_nonneg b.1,sq_nonneg b.2.1,sq_nonneg b.2.2]
    exact ⟨alongX,0,by simp [Axis.param,hb]⟩
  let d : Axis := ⟨r⁻¹ • b,by rw [dot_scal,dot_scale',← hr]; field_simp⟩
  let a := Real.log (γ b + r)
  have ha : Real.exp a = γ b + r := Real.exp_log (add_pos_of_pos_of_nonneg (γ_pos _) (Real.sqrt_nonneg _))
  have hneg : (γ b + r)⁻¹ = γ b - r := by
    apply inv_eq_of_mul_eq_one_right
    nlinarith [γ_sq b]
  have hs : Real.sinh a = r := by
    rw [Real.sinh_eq,Real.exp_neg,ha,hneg]
    ring
  refine ⟨d,-a,?_⟩
  rw [Axis.param,Real.sinh_neg,neg_neg,hs]
  exact smul_inv_smul₀ he b

lemma back (b : Space3) (q : Four) : boost b (boost (-b) q) = q := (frame b).right q

lemma good_boost {f : Four → ℝ} (hf : Lie.Good f) (b : Space3) :
    Lie.Good (f ∘ boost b) := by
  let h : Four ≃ₜ Four := {
    toFun := boost b
    invFun := boost (-b)
    left_inv := inverse b
    right_inv := back b
    continuous_toFun := continuous_boost _
    continuous_invFun := continuous_boost _ }
  exact ⟨hf.smooth.comp (B _).contDiff,hf.compact.comp_homeomorph h⟩

variable (O : System s) (h : O.Tensorial)
include h in
lemma cov_all (b : Space3) {f : Four → ℝ} (hf : Lie.Good f) (u v w z : Four) :
    Lie.W (F s).measure (F s).momentum (t O) (f ∘ boost b) u v w z =
      Lie.W (F s).measure (F s).momentum (t O) f
        (boost b u) (boost b v) (boost b w) (boost b z) := by
  obtain ⟨d,a,rfl⟩ := direction b
  have he : ∀ p, pull (d.lift 1 (-a)) (liftTest hf) (Corr.down p) =
      ↑((f ∘ boost (d.param a)) p) := by
    intro p
    change liftTest hf (d.lift 1 (-a) (Corr.down p)) = _
    have e : d.param (-a) = -d.param a := by simp [Axis.param]
    rw [Corr.down_lift,e,neg_neg,liftTest_apply]
    rfl
  rw [identify O u v w z _ he,polar_cov O.vectors (O.boosts h),pair_real,pair_real,
    identify O _ _ _ _ _ (liftTest_apply hf)]

lemma test_boost {Y : Type} [MeasurableSpace Y] {ν : Measure Y} {p : Y → Four}
    {v : Y → ℝ} (b : Space3) (h : Lie.Testable ν p v) :
    Lie.Testable ν (boost b ∘ p) v := by
  intro f hf
  simpa only [Lie.integrand,comp_apply] using! h _ (good_boost hf b)

include h in
theorem carries (b : Space3) : Mass.Carries (F s).measure (F s).momentum (t O) b := by
  intro u v w z
  have ht := (local_finite O).regular (F s).measurable
  refine Mass.compare (test_boost b (ht (boost (-b) u) (boost (-b) v) (boost (-b) w)
    (boost (-b) z))) (ht u v w z) ?_
  · intro f hf
    have he := cov_all O h b hf (boost (-b) u) (boost (-b) v) (boost (-b) w) (boost (-b) z)
    simp only [back] at he
    simpa only [Lie.W,Lie.avg,Lie.integrand,comp_apply] using! he

end SpinGap.Pilot.Full
