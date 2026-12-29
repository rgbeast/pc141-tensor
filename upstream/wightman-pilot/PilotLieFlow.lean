module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import PilotLieForm

@[expose] public section

/-! Differentiation of real boosts under the null-shell integral.
We use compact test support and local finiteness. No generator on
the dense domain of the quantum fields is assumed. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Lie
open Profile Pairing

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {p : Y → Four}
    {f g : Four → ℝ} {w z : Y → ℝ}

def flow (i : J) (a : ℝ) (q : Four) := boost ((axis i).param a) q

lemma flow_zero (i : J) (q : Four) : flow i 0 q = q := by
  simp [flow,Axis.param,zero_boost]

lemma param_neg (i : J) (t : ℝ) : (axis i).param (-t) = -(axis i).param t := by
  simp [Axis.param,neg_smul]

lemma flow_inv (i : J) (t : ℝ) (q : Four) : flow i (-t) (flow i t q) = q := by
  rw [flow,flow,param_neg,inverse]

lemma time_flow (i : J) (a : ℝ) (q : Four) :
    (flow i a q).1 = Real.cosh a * q.1 + Real.sinh a * coord i q :=
  (axis i).boost_time _ _

lemma space_flow (i : J) (a : ℝ) (q : Four) :
    (flow i a q).2 = q.2 + ((Real.cosh a - 1) * coord i q + Real.sinh a * q.1) • dir i :=
  (axis i).boost_space _ _

lemma coord_flow (i : J) (a : ℝ) (q : Four) :
    coord i (flow i a q) = Real.cosh a * coord i q + Real.sinh a * q.1 := by
  rw [coord,space_flow,dot_add',dot_scale',basis,show delta i i = 1 by simp [delta],coord]
  ring

lemma continuous_flow (i : J) : Continuous (fun y : ℝ × Four => flow i y.1 y.2) := by
  have h : Continuous (coord i) := (coord_smooth i).continuous
  change Continuous (fun y : ℝ × Four =>
    ((flow i y.1 y.2).1,(flow i y.1 y.2).2))
  apply Continuous.prodMk
  · simp only [time_flow]
    fun_prop
  · simp only [space_flow]
    fun_prop

lemma derivative (i : J) (q : Four) (t : ℝ) :
    HasDerivAt (fun a => flow i a q) (K i (flow i t q)) t := by
  have ht := ((Real.hasDerivAt_cosh t).mul_const q.1).add
    ((Real.hasDerivAt_sinh t).mul_const (coord i q))
  have hs := (((((Real.hasDerivAt_cosh t).sub_const 1).mul_const (coord i q)).add
    ((Real.hasDerivAt_sinh t).mul_const q.1)).smul_const (dir i)).const_add q.2
  convert! ht.prodMk hs using 1
  · funext a
    exact Prod.ext (time_flow i a q) (space_flow i a q)
  · rw [K_apply,coord_flow,time_flow,add_comm (Real.cosh t * coord i q),
      add_comm (Real.cosh t * q.1)]

lemma derivative_zero (i : J) (q : Four) :
    HasDerivAt (fun a => flow i a q) (K i q) 0 := by simpa [flow_zero] using! derivative i q 0

lemma Good.derivative (hf : Good f) (i : J) (q : Four) (t : ℝ) :
    HasDerivAt (fun a => f (flow i a q)) (X (K i) f (flow i t q)) t :=
  (hf.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (Lie.derivative i q t)

lemma Good.transport (hf : Good f) (i : J) (a : ℝ) : Good (f ∘ flow i a) := by
  let h : Four ≃ₜ Four := {
    toFun := flow i a
    invFun := flow i (-a)
    left_inv := flow_inv i a
    right_inv := fun q => by simpa only [neg_neg] using! flow_inv i (-a) q
    continuous_toFun := continuous_boost _
    continuous_invFun := continuous_boost _ }
  exact ⟨hf.smooth.comp (B _).contDiff,hf.compact.comp_homeomorph h⟩

lemma Good.support_uniform (hf : Good f) (i : J) :
    ∃ r, ∀ u ∈ Metric.ball (0:ℝ) 1, ∀ q : Four, r < ‖q‖ → f (flow i u q) = 0 := by
  have hs : IsCompact ((Metric.closedBall (0:ℝ) 1) ×ˢ tsupport f) :=
    (isCompact_closedBall _ _).prod hf.compact
  obtain ⟨r,hr⟩ := hs.exists_bound_of_continuousOn (continuous_flow i).continuousOn
  refine ⟨r,fun u hu q hq => ?_⟩
  by_contra hn
  have hm : -u ∈ Metric.closedBall (0:ℝ) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,norm_neg]
    rw [Metric.mem_ball,dist_zero_right] at hu
    exact hu.le
  have he := hr (-u,flow i u q) ⟨hm,subset_tsupport _ hn⟩
  exact not_le_of_gt hq (by simpa [flow_inv] using! he)

theorem change_test (hp : Measurable p) (hw : BoundedMass μ p w) (hf : Good f) (i : J) :
    HasDerivAt (fun a => avg μ p (f ∘ flow i a) w) (avg μ p (X (K i) f) w) 0 := by
  let A (a : ℝ) (x : Y) := f (flow i a (p x)) * w x
  let g := X (K i) f
  let B (a : ℝ) (x : Y) := g (flow i a (p x)) * w x
  have hg : Good g := hf.act _
  have hi (a : ℝ) : Integrable (A a) μ := hw.test hp _ (hf.transport i a)
  have hi' (a : ℝ) : Integrable (B a) μ := hw.test hp _ (hg.transport i a)
  obtain ⟨r,hr⟩ := hg.support_uniform i
  obtain ⟨C,hC⟩ := hg.compact.exists_bound_of_continuous hg.smooth.continuous
  let bound := (ballSet p r).indicator (fun x => C * ‖w x‖)
  have hm : Integrable bound μ :=
    (integrable_indicator_iff (measurable_ball hp r)).mpr ((hw r).norm.const_mul C)
  have hb : ∀ᵐ x ∂μ, ∀ a ∈ Metric.ball (0:ℝ) 1, ‖B a x‖ ≤ bound x := by
    filter_upwards with x a ha
    by_cases h : x ∈ ballSet p r
    · dsimp only [B,bound]
      rw [norm_mul,indicator_of_mem h]
      exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
    · have hr' := hr a ha (p x) (lt_of_not_ge h)
      dsimp only [B,bound]
      rw [hr',zero_mul,norm_zero,indicator_of_notMem h]
  have hd : ∀ᵐ x ∂μ, ∀ a ∈ Metric.ball (0:ℝ) 1, HasDerivAt (fun t => A t x) (B a x) a :=
    ae_of_all _ fun x a _ => (hf.derivative i (p x) a).mul_const _
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := A) (Metric.ball_mem_nhds (0:ℝ) zero_lt_one) (Eventually.of_forall fun a => (hi a).aestronglyMeasurable)
    (hi 0) (hi' 0).aestronglyMeasurable hb hm hd).2
  have eq : B 0 = integrand p g w := by funext x; rw [integrand]; simp only [B,flow_zero]
  rw [eq] at h
  exact h

end SpinGap.Pilot.Lie
