module

public import PilotMassContract

@[expose] public section

/-! Upgrade weak identities to identities of positive measures in
momentum space. Multiplicities are retained until after integration. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Mass
open Profile Lie
open Flux (Ix)
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {p : Y → Four}
    {T : Y → Lie.Tensor} {f : Four → ℝ}

variable {w z : Y → ℝ} {g : Four → ℝ} {B : Set Four}

lemma open_set (hp : Measurable p) (hw : Vanish μ p w) (hf : Good f) (hB : IsOpen B) :
    ∫ x in p ⁻¹' B, integrand p f w x ∂μ = 0 := by
  obtain ⟨a,ha,_,hb,ht⟩ := approximate hB
  let g n x := integrand p f w x * a n (p x)
  have hg (n : ℕ) : Integrable (g n) μ ∧ ∫ x, g n x ∂μ = 0 := by
    have e : g n = integrand p (fun q => f q * a n q) w := by
      funext x
      simp only [g,integrand,mul_right_comm]
    rw [e]
    exact hw _ (hf.times (ha n))
  rw [← integral_indicator (hp hB.measurableSet)]
  refine tendsto_nhds_unique (f := fun n => ∫ x, g n x ∂μ)
    (tendsto_integral_of_dominated_convergence (fun x => ‖integrand p f w x‖)
      (fun n => (hg n).1.1) (hw _ hf).1.norm ?_ ?_) ?_
  · intro n
    filter_upwards with x
    dsimp only [g]
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb _ _)
  · filter_upwards with x
    have h := (tendsto_const_nhds (x := integrand p f w x)).mul (ht (p x))
    by_cases e : p x ∈ B <;> simpa [e,g] using! h
  · simp_rw [fun n => (hg n).2]
    exact tendsto_const_nhds

def weighted (μ : Measure Y) (p : Y → Four) (w : Y → ℝ) :=
  (μ.withDensity (fun x => ENNReal.ofReal (w x))).map p

lemma weighted_apply (hp : Measurable p) (hB : MeasurableSet B) :
    weighted μ p w B = ∫⁻ x in p ⁻¹' B, ENNReal.ofReal (w x) ∂μ := by
  rw [weighted,Measure.map_apply hp hB,withDensity_apply _ (hp hB)]

lemma finite_weighted (p : Y → Four) (hw : Integrable w μ) :
    IsFiniteMeasure (weighted μ p w) := by
  let := isFiniteMeasure_withDensity hw.lintegral_lt_top.ne
  exact Measure.isFiniteMeasure_map _ p

lemma sides (hp : Measurable p) (hw : Vanish μ p w) (hf : Good f) :
    weighted μ p (integrand p f w) = weighted μ p (fun x => -integrand p f w x) := by
  have hi := (hw _ hf).1
  let := finite_weighted p hi
  let := finite_weighted p (show Integrable (fun x => -integrand p f w x) μ from hi.neg)
  apply Measure.ext
  intro s _
  rw [s.measure_eq_iInf_isOpen,s.measure_eq_iInf_isOpen]
  refine iInf_congr fun B => iInf_congr fun _ => iInf_congr fun hB => ?_
  rw [weighted_apply hp hB.measurableSet,weighted_apply hp hB.measurableSet]
  have hj : IntegrableOn (integrand p f w) (p ⁻¹' B) μ := hi.integrableOn
  have he := open_set hp hw hf hB
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hj,sub_eq_zero] at he
  exact (ENNReal.toReal_eq_toReal_iff' hj.lintegral_lt_top.ne hj.neg.lintegral_lt_top.ne).mp he

lemma weighted_test (hp : Measurable p) (hw : AEMeasurable w μ)
    {k : Four → ℝ≥0∞} (hk : Measurable k) :
    (∫⁻ q, k q ∂weighted μ p w) = ∫⁻ x, ENNReal.ofReal (w x) * k (p x) ∂μ := by
  rw [weighted,lintegral_map hk hp,lintegral_withDensity_eq_lintegral_mul₀ (g := fun x => k (p x)) hw.ennreal_ofReal
    (hk.comp hp).aemeasurable]
  rfl

lemma mul_nonneg_weight (hp : Measurable p) (hw : Vanish μ p w)
    (hg : Continuous g) (hn : ∀ q, 0 ≤ g q) :
    Vanish μ p (fun x => g (p x) * w x) := by
  intro f hf
  have hi := (hw _ hf).1
  have e : integrand p f (fun x => g (p x) * w x) =
      fun x => integrand p f w x * g (p x) := by
    funext x
    simp only [integrand,mul_left_comm,mul_comm]
  have hj : Integrable (fun x => integrand p f w x * g (p x)) μ := by
    obtain ⟨C,hC⟩ := hf.compact.isCompact.exists_bound_of_continuousOn hg.continuousOn
    refine (hi.norm.mul_const C).mono' (hi.1.mul (hg.measurable.comp hp).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_mul]
    by_cases hx : f (p x) = 0
    · simp [integrand,hx]
    exact mul_le_mul_of_nonneg_left (hC _ (subset_tsupport _ hx)) (norm_nonneg _)
  refine ⟨e.symm ▸ hj,?_⟩
  have k := hg.measurable.ennreal_ofReal
  have he := congrArg (fun ν : Measure Four => ∫⁻ q, ENNReal.ofReal (g q) ∂ν) (sides hp hw hf)
  rw [weighted_test hp hi.1.aemeasurable k,weighted_test hp hi.1.aemeasurable.fun_neg k] at he
  rw [avg,e,integral_eq_lintegral_pos_part_sub_lintegral_neg_part hj,sub_eq_zero]
  simp only [← neg_mul,ENNReal.ofReal_mul' (hn _),he]

lemma mul_cont (hp : Measurable p) (hw : Vanish μ p w) (hg : Continuous g) :
    Vanish μ p (fun x => g (p x) * w x) := by
  have hp' := mul_nonneg_weight hp hw (hg.max (continuous_const (y := 0))) (fun _ => le_max_right _ _)
  have hn' := mul_nonneg_weight hp hw (hg.neg.max (continuous_const (y := 0))) (fun _ => le_max_right _ _)
  apply (vsub hp' hn').congr
  filter_upwards with x
  rw [← sub_mul]
  congr 1
  simp only [Pi.neg_apply]
  cases le_total (g (p x)) 0 with
  | inl h => rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
  | inr h => rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]

theorem balance (hp : Measurable p) (hw : Vanish μ p w) :
    weighted μ p w = weighted μ p (fun x => -w x) := by
  apply Measure.ext
  intro s hs
  let A (n : ℕ) := s ∩ Metric.closedBall (0 : Four) (n : ℝ)
  have hm : Monotone A := fun _ _ h => inter_subset_inter_right _ (Metric.closedBall_subset_closedBall
    (Nat.cast_le.mpr h))
  have hu : s = ⋃ n, A n := by
    ext x
    simp only [A,mem_iUnion,mem_inter_iff,Metric.mem_closedBall,dist_zero_right]
    exact ⟨fun hx => (exists_nat_gt ‖x‖).imp (fun _ h => ⟨hx,h.le⟩),fun ⟨_,h,_⟩ => h⟩
  rw [hu,hm.measure_iUnion,hm.measure_iUnion]
  refine iSup_congr fun n => ?_
  let b : ContDiffBump (0 : Four) := ⟨n+1,n+2,by positivity,by linarith⟩
  have he := congrArg (fun ν : Measure Four => ν (A n)) (sides hp hw
    (show Good (b : Four → ℝ) from ⟨b.contDiff,b.hasCompactSupport⟩))
  have ha : MeasurableSet (A n) := hs.inter measurableSet_closedBall
  have h : integrand p b w =ᵐ[μ.restrict (p ⁻¹' A n)] w := by
    filter_upwards [ae_restrict_mem (hp ha)] with x hx
    have hb := Metric.closedBall_subset_closedBall
      (show (↑n : ℝ) ≤ b.rIn from le_add_of_nonneg_right zero_le_one) hx.2
    rw [integrand,b.one_of_mem_closedBall hb,one_mul]
  rw [weighted_apply hp ha,weighted_apply hp ha] at he ⊢
  refine Eq.trans (lintegral_congr_ae ?_) (he.trans (lintegral_congr_ae ?_)) <;>
    filter_upwards [h] with x hx <;> rw [hx]

lemma unweight (hp : Measurable p) (hB : MeasurableSet B)
    (hg : Measurable g) (hg' : ∀ q ∈ B, 0 < g q) (hw : Measurable w) :
    (∫⁻ q, B.indicator (fun z => (ENNReal.ofReal (g z))⁻¹) q
      ∂weighted μ p (fun x => g (p x) * w x)) =
    ∫⁻ x in p ⁻¹' B, ENNReal.ofReal (w x) ∂μ := by
  rw [weighted_test (w := fun x => g (p x) * w x) hp (((hg.comp hp).mul hw).aemeasurable)
    (hg.ennreal_ofReal.fun_inv.indicator hB),← lintegral_indicator (hp hB)]
  apply lintegral_congr
  intro x
  by_cases h : p x ∈ B
  · have a := hg' _ h
    rw [indicator_of_mem h,indicator_of_mem (show x ∈ p ⁻¹' B from h),
      ENNReal.ofReal_mul a.le,mul_comm (ENNReal.ofReal (g (p x))),mul_assoc,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr a).ne' ENNReal.ofReal_ne_top,mul_one]
  · rw [indicator_of_notMem h,indicator_of_notMem (show x ∉ p ⁻¹' B from h),mul_zero]

lemma posPart (hp : Measurable p) (hB : MeasurableSet B)
    (hw : Measurable w) (hz : Measurable z)
    (hz' : ∀ x, p x ∈ B → 0 ≤ z x) :
    (∫⁻ x in p ⁻¹' B, ENNReal.ofReal (w x) ∂μ) =
      (∫⁻ x in p ⁻¹' B, ENNReal.ofReal (w x - z x) ∂μ) +
      ∫⁻ x in p ⁻¹' B, ENNReal.ofReal (min (w x) (z x)) ∂μ := by
  rw [← lintegral_add_right _ (hw.min hz).ennreal_ofReal]
  apply setLIntegral_congr_fun (hp hB)
  intro x hx
  dsimp only
  rcases le_total (w x) (z x) with h|h
  · rw [min_eq_left h, ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h),zero_add]
  · rw [min_eq_right h,← ENNReal.ofReal_add (sub_nonneg.mpr h) (hz' _ hx),sub_add_cancel]

/-- A polynomial clearing factor may vanish away from B. The positive
densities need not have finite integrals on B. -/
theorem positive_eq (hp : Measurable p) (hB : MeasurableSet B)
    (hg : Measurable g) (hg' : ∀ q ∈ B, 0 < g q)
    (hw : Measurable w) (hz : Measurable z)
    (hw' : ∀ x, p x ∈ B → 0 ≤ w x) (hz' : ∀ x, p x ∈ B → 0 ≤ z x)
    (h : Vanish μ p (fun x => g (p x) * (w x - z x))) :
    (∫⁻ x in p ⁻¹' B, ENNReal.ofReal (w x) ∂μ) =
      ∫⁻ x in p ⁻¹' B, ENNReal.ofReal (z x) ∂μ := by
  have e := balance hp h
  simp only [← mul_neg,neg_sub] at e
  rw [posPart hp hB hw hz hz',posPart hp hB hz hw hw',
    ← unweight hp hB hg hg' (hw.fun_sub hz),← unweight hp hB hg hg' (hz.fun_sub hw),e]
  simp only [min_comm]

end SpinGap.Pilot.Mass
