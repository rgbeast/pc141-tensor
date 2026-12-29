module

public import Diagonal

@[expose] public section

/-! Strong heat derivative at every strictly positive time. The
operator giving the derivative is bounded, even in the gapless case. -/
open MeasureTheory Set Filter Topology
open scoped Real InnerProductSpace
noncomputable section
namespace SpinGap.Diagonal.Resolution
variable {s a t : ℝ}

def heatRate (s e : ℝ) := Real.exp (-(s * max 0 e)) * (-max 0 e)

lemma heatRate_bound (ha : 0 < a) (hs : a ≤ s) (e : ℝ) : |heatRate s e| ≤ a⁻¹ := by
  let m := max 0 e
  have hm : 0 ≤ m := le_max_left _ _
  have hm' : a * m ≤ s * m := mul_le_mul_of_nonneg_right hs hm
  have he : a * m ≤ Real.exp (s * m) :=
    hm'.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  rw [heatRate,abs_mul,abs_neg,abs_of_nonneg hm,abs_of_pos (Real.exp_pos _),
    Real.exp_neg,mul_comm,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),
    le_inv_mul_iff₀ ha]
  exact he

lemma heatRate_ok (hs : 0 < s) : Admissible (heatRate s) :=
  ⟨by unfold heatRate; fun_prop,s⁻¹,heatRate_bound hs le_rfl⟩

lemma heat_scalar_derivative (hs : 0 < s) (e : ℝ) :
    HasDerivAt (fun t => heat 0 t e) (heatRate s e) s := by
  have hd := (((hasDerivAt_id' s).mul_const (max 0 e)).neg.exp)
  rw [one_mul] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hs] with r hr
  rw [heat,max_eq_left (le_of_lt hr),Pi.neg_apply]

lemma heat_slope_bound (ha : 0 < a) (hs : a < s) (ht : a < t) (hn : t ≠ s) (e : ℝ) :
    |slope (fun r => heat 0 r e) s t| ≤ a⁻¹ := by
  rw [slope_def_field,abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hn))]
  simp only [← Real.norm_eq_abs]
  apply Convex.norm_image_sub_le_of_norm_deriv_le _ _ (convex_Ioi a) hs ht
  · intro x hx
    exact (heat_scalar_derivative (ha.trans hx) e).differentiableAt
  · intro x hx
    rw [(heat_scalar_derivative (ha.trans hx) e).deriv,Real.norm_eq_abs]
    exact heatRate_bound ha (le_of_lt hx) e

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (R : Resolution E)

/-- The spectral multiplier with value minus E exp(-s E) at energy E. -/
def heatDerivative (s : ℝ) := R.mult (heatRate s)

lemma heatDerivative_bound (hs : 0 < s) : ‖R.heatDerivative s‖ ≤ s⁻¹ :=
  R.op_bound (heatRate_ok hs).1 (inv_nonneg.mpr hs.le) (heatRate_bound hs le_rfl)

theorem heat_strong (hs : 0 < s) (u : E) :
    HasDerivAt (fun t => R.U 0 t u) (R.heatDerivative s u) s := by
  let a := s / 2
  have ha : 0 < a := half_pos hs
  have hl : a < s := half_lt_self hs
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_zero_iff_norm_tendsto_zero.mp
  apply R.strong_zero (a⁻¹ • u) _
    (fun t e => a * (slope (fun r => heat 0 r e) s t - heatRate s e))
  · apply Eventually.of_forall
    intro t
    rw [slope_def_module]
    filter_upwards [R.sub ((t-s)⁻¹ • (R.U 0 t u - R.U 0 s u)) (R.heatDerivative s u),
      R.scale (t-s)⁻¹ (R.U 0 t u - R.U 0 s u),R.sub (R.U 0 t u) (R.U 0 s u),
      R.eval _ (heat_ok le_rfl t) u,R.eval _ (heat_ok le_rfl s) u,
      R.eval _ (heatRate_ok hs) u,R.scale a⁻¹ u] with x h h₁ h₂ h₃ h₄ h₅ h₆
    rw [h,h₁,h₂,U,U,h₃,h₄,heatDerivative,h₅,h₆,slope_def_module,
      ← sub_smul,smul_smul,← sub_smul,smul_smul,smul_eq_mul,
      mul_comm a, mul_assoc,mul_inv_cancel₀ ha.ne',mul_one]
  · intro e
    simpa using! ((hasDerivAt_iff_tendsto_slope.mp
      (heat_scalar_derivative hs e)).sub_const (heatRate s e)).const_mul a
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hl)]
      with t hn ht e
    rw [abs_mul,abs_of_pos ha]
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) ha.le).trans ?_
    rw [mul_add]
    have h1 := mul_le_mul_of_nonneg_left (heat_slope_bound ha hl ht hn e) ha.le
    have h2 := mul_le_mul_of_nonneg_left (heatRate_bound ha hl.le e) ha.le
    rw [mul_inv_cancel₀ ha.ne'] at h1 h2
    linarith

theorem heat_matrix (hs : 0 < s) (u v : E) :
    HasDerivAt (fun t => ⟪u,R.U 0 t v⟫_ℂ) ⟪u,R.heatDerivative s v⟫_ℂ s :=
  ((innerSL ℂ u).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (R.heat_strong hs v)

end SpinGap.Diagonal.Resolution
