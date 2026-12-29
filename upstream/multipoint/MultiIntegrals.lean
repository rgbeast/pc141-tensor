module

public import MultiFamilies

@[expose] public section

/-! Fubini for the four independent copies of a compactly parametrized word. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Multi
open Profile Tube

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]

lemma compact_int {B : Type} [NormedAddCommGroup B] {f : Y → B} (h : Continuous f) :
    Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma inner_avg {f : Y → E} (h : Continuous f) (u : E) :
    ⟪∫ x, f x ∂μ,u⟫_ℂ = ∫ x, ⟪f x,u⟫_ℂ ∂μ := by
  rw [← inner_conj_symm,← integral_inner (compact_int μ h),← integral_conj]
  simp only [inner_conj_symm]

lemma inner_avg_avg {f g : Y → E} (h : Continuous f) (k : Continuous g) :
    ⟪∫ x, f x ∂μ,∫ y, g y ∂μ⟫_ℂ = ∫ x, ∫ y, ⟪f x,g y⟫_ℂ ∂μ ∂μ := by
  rw [inner_avg μ h]
  simp only [integral_inner (compact_int μ k)]

variable [SecondCountableTopology Y]

lemma expand_four {f g : Y × Y → E} (h : Continuous f) (k : Continuous g) :
    ⟪∫ x, f x ∂μ.prod μ,∫ y, g y ∂μ.prod μ⟫_ℂ =
    ∫ x, ∫ y, ∫ z, ∫ w, ⟪f (x,y),g (z,w)⟫_ℂ ∂μ ∂μ ∂μ ∂μ := by
  rw [inner_avg (μ.prod μ) h]
  rw [integral_prod _ (compact_int _ (h.inner continuous_const))]
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards with y
  rw [← integral_inner (compact_int _ k),integral_prod _
    (compact_int _ (continuous_const.inner k))]

/-- Exchange only the middle two copies. Integrability on the triple
product is proved for each fixed value of the first variable. -/
theorem regroup_integral {f g h : Y × Y → E}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (he : ∀ x y z w, ⟪f (x,y),f (z,w)⟫_ℂ = ⟪g (x,z),h (y,w)⟫_ℂ) :
    ⟪∫ p, f p ∂μ.prod μ,∫ p, f p ∂μ.prod μ⟫_ℂ =
    ⟪∫ p, g p ∂μ.prod μ,∫ p, h p ∂μ.prod μ⟫_ℂ := by
  rw [expand_four μ hf hf,expand_four μ hg hh]
  apply integral_congr_ae
  filter_upwards with x
  simp only [he]
  have hc : Continuous (fun p : (Y × Y) × Y => ⟪g (x,p.1.2),h (p.1.1,p.2)⟫_ℂ) :=
    (hg.comp (continuous_const.prodMk (continuous_snd.comp continuous_fst))).inner
      (hh.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  exact integral_integral_swap (f := fun y z => ∫ w, ⟪g (x,z),h (y,w)⟫_ℂ ∂μ)
    (compact_int ((μ.prod μ).prod μ) hc).integral_prod_left

end SpinGap.Pilot.Multi
namespace SpinGap.Pilot.Wightman.Multiplet
open Profile Tube
open Multi
open Fields (Args turn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : Wightman.System d L} {n : ℕ}
    {Tag : Type} {r : Tag → ℕ} (M : Wightman.Multiplet W r)

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
variable {a : Axis} {s : ℝ} {P : Y → Config r} {c : Y → ℂ}

def weight (c : Y → ℂ) (p : Y × Y) := c p.1 * conj (c p.2)

def weightedLeft (a : Axis) (s : ℝ) (P : Y → Config r) (c : Y → ℂ) (p : Y × Y) :=
  weight c p • M.left a s (P p.1) (P p.2)

def weightedJoint (a : Axis) (P : Y → Config r) (c : Y → ℂ) (p : Y × Y) :=
  weight c p • M.joint a (P p.1) (P p.2)

def avgLeft (a : Axis) (s : ℝ) (P : Y → Config r) (c : Y → ℂ) :=
  ∫ p, M.weightedLeft a s P c p ∂μ.prod μ

def avgJoint (a : Axis) (P : Y → Config r) (c : Y → ℂ) :=
  ∫ p, M.weightedJoint a P c p ∂μ.prod μ

section Continuity
omit [MeasurableSpace Y] [CompactSpace Y] [SecondCountableTopology Y] [BorelSpace Y] [IsFiniteMeasure μ]

lemma weight_cont (hc : Continuous c) : Continuous (weight c) :=
  (hc.comp continuous_fst).mul (hc.comp continuous_snd).star

lemma weightedLeft_cont (hw : W.Fixed) (h : Moving P) (hc : Continuous c)
    (hp : ∀ x, Corner a (P x)) (hs : 0 ≤ s) :
    Continuous (M.weightedLeft a s P c) :=
  (weight_cont hc).smul (M.moving_left hw (h.comp continuous_fst) (h.comp continuous_snd)
    (fun x => hp x.1) (fun x => hp x.2) hs)

lemma weightedJoint_cont (hw : W.Fixed) (h : Moving P) (hc : Continuous c)
    (hp : ∀ x, Corner a (P x)) :
    Continuous (M.weightedJoint a P c) :=
  (weight_cont hc).smul (M.moving_joint hw (h.comp continuous_fst) (h.comp continuous_snd)
    (fun x => hp x.1) (fun x => hp x.2))

end Continuity

variable (A : StressTensor W)

/-- Double reflection of a compact continuous superposition. No
ordering between two independent copies is required. -/
theorem avg_double (hw : W.Fixed) (h : Moving P) (hc : Continuous c)
    (hp : ∀ x, Corner a (P x)) (hs : 0 ≤ s) :
    ⟪M.avgLeft μ a s P c,M.avgLeft μ a s P c⟫_ℂ =
    ⟪M.avgJoint μ a P c,A.input.R.U 0 s (M.avgJoint μ a P c)⟫_ℂ := by
  have hl := M.weightedLeft_cont hw h hc hp hs
  have hr := M.weightedJoint_cont hw h hc hp
  let U := A.input.R.U 0 s
  unfold avgLeft avgJoint
  rw [← U.integral_comp_comm (compact_int (μ.prod μ) hr)]
  refine regroup_integral μ hl hr (U.continuous.comp hr) ?_
  intro x y z w
  simp only [weightedLeft,weightedJoint,weight,_root_.map_smul,
    inner_smul_left,inner_smul_right,map_mul,starRingEnd_self_apply]
  rw [M.double A hw (hp x) (hp y) (hp z) (hp w) hs]
  dsimp only [U]
  ring

lemma avg_insert (hw : W.Fixed) (h : Moving P) (hc : Continuous c)
    (hp : ∀ x, Corner a (P x)) (hs : 0 ≤ s) {H : Config r} (hi : Ahead a H) :
    ⟪M.avgLeft μ a s P c,M.axisState a H⟫_ℂ =
    ∫ p, conj (c p.1) * c p.2 * M.evaluate (Multi.pair s (P p.1) (P p.2) + H) ∂μ.prod μ := by
  rw [avgLeft,inner_avg _ (M.weightedLeft_cont hw h hc hp hs)]
  apply integral_congr_ae
  filter_upwards with p
  rw [weightedLeft,weight,inner_smul_left,M.left_insert hw (hp _) (hp _) hs hi,
    map_mul,starRingEnd_self_apply]

include A in
theorem avg_bound (hw : W.Fixed) (h : Moving P) (hc : Continuous c)
    (hp : ∀ x, Corner a (P x)) (hs : 0 ≤ s) :
    ‖M.avgLeft μ a s P c‖ ≤ ‖M.avgJoint μ a P c‖ := by
  have he := M.avg_double μ A hw h hc hp hs
  rw [← half_heat _ hs] at he
  have hn := congrArg Complex.re he
  simp only [← RCLike.re_to_complex, inner_self_eq_norm_sq] at hn
  let R := A.input.R
  have hu : ‖R.U 0 (s/2)‖ ≤ 1 :=
    R.op_bound (Diagonal.Resolution.heat_ok le_rfl (s/2)).1 zero_le_one
      (fun _ => Diagonal.Resolution.clipped le_rfl)
  have hb := (R.U 0 (s/2)).le_of_opNorm_le hu (M.avgJoint μ a P c)
  rw [one_mul] at hb
  exact le_trans (abs_le_of_sq_le_sq' hn.le (norm_nonneg _)).2 hb

end SpinGap.Pilot.Wightman.Multiplet
