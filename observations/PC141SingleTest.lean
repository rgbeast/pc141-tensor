module

public import CriterionSpin
public import PC141Stability
public import TensorWightman.ShapeLimits

/-!
# A single joint shear test for the open spin window

The older CriterionMask and CriterionSpin already give a positive
four-term integral. We use the same construction in the momentum
normalization of cutoff, then reduce the functional to the 12,12 entry
by shear_formula. This is a nonlocal real-time test on a full continuum
distribution. It is not a finite collection of Euclidean samples.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate ContDiff
open TensorWightman TensorWightman.QFT
open TensorWightman.QFT.Reconstruction TensorWightman.QFT.JointVacuum
open TensorWightman.QFT.ComponentData
open PC141.Tensor
open Profile
open Corr (SpaceTest)
open SpinGap.Pilot.Wightman.FieldsOn (spinWindow spinWindow_open probeCoefficient)
open SpinGap.Pilot.Criterion (smooth_window as_pair orbit_regular)

namespace PC141.Observations.SingleWindow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {M : Last.Motion E} {v : E} {μ : Measure H4} {S : Set H4}
open Last Last.Bochner

structure Positive (S : Set H4) (f : SpaceTest) : Prop where
  real : ∀ p, (f p).im = 0
  inside : ∀ p ∈ S, 0 < (f p).re
  outside : ∀ p ∉ S, f p = 0

theorem exists_weight (hs : IsOpen S) : ∃ f, Positive S f := by
  obtain ⟨f,hr,hp,hz⟩ := smooth_window hs
  exact ⟨f,hr,hp,hz⟩

theorem Positive.nonneg {f : SpaceTest} (h : Positive S f) (p : H4) : 0 ≤ (f p).re := by
  by_cases hp : p ∈ S
  · exact (h.inside p hp).le
  rw [h.outside p hp,Complex.zero_re]

theorem evaluate [IsFiniteMeasure μ] (h : Law M v μ) (f : SpaceTest) :
    (∫ x, Bochner.transform f x * ⟪v,M.shift (scale x) v⟫_ℂ) = ∫ p, f p ∂μ := by
  let g := Bochner.transform f
  let F := fun x p => g x * wave (scale x) p
  have hi : Integrable (uncurry F) (volume.prod μ) := by
    apply (g.integrable.norm.mul_prod (integrable_const (1:ℝ))).mono'
    · exact ((g.continuous.comp continuous_fst).mul
        (wave_continuous.comp ((scale_continuous.comp continuous_fst).prodMk
          continuous_snd))).aestronglyMeasurable
    · filter_upwards with q
      change ‖g q.1 * wave (scale q.1) q.2‖ ≤ ‖g q.1‖ * 1
      rw [norm_mul,wave_norm]
  simp only [← h _,charFun,← integral_const_mul]
  refine (integral_integral_swap hi).trans ?_
  apply integral_congr_ae
  filter_upwards with p
  conv_rhs => rw [Bochner.inverse]
  apply integral_congr_ae
  filter_upwards with x
  simp only [F,g,scale,wave_mode]
  exact mul_comm _ _

variable {f : SpaceTest}

theorem detect [CompleteSpace E] (h : Regular M v) (hs : IsOpen S) (hf : Positive S f) :
    let z := ∫ x, Bochner.transform f x * Cluster.pair M v v (scale x)
    z.im = 0 ∧ 0 ≤ z.re ∧ (z.re = 0 ↔ SpectralZero (Cluster.pair M v v) S) := by
  dsimp only [Cluster.pair]
  have hx : SpectralZero (Cluster.pair M v v) S ↔ h.lawMeasure S = 0 := h.spectral_zero_iff hs
  rw [evaluate h.bochner,hx]
  have hi : Integrable (fun p => f p) h.lawMeasure :=
    (integrable_const _).mono' f.continuous.aestronglyMeasurable
      (Eventually.of_forall fun p => f.norm_le_seminorm ℂ p)
  have him : (∫ p, f p ∂h.lawMeasure).im = ∫ p, (f p).im ∂h.lawMeasure := (integral_im hi).symm
  have hre : (∫ p, f p ∂h.lawMeasure).re = ∫ p, (f p).re ∂h.lawMeasure := (integral_re hi).symm
  rw [him,hre]
  have hn : 0 ≤ fun p => (f p).re := hf.nonneg
  refine ⟨?_,integral_nonneg hn,?_⟩
  · simp only [hf.real,integral_zero]
  rw [integral_eq_zero_iff_of_nonneg hn hi.re,measure_eq_zero_iff_ae_notMem]
  constructor
  · intro h
    filter_upwards [h] with p hp
    exact fun hv => (hf.inside p hv).ne' hp
  · intro h
    filter_upwards [h] with p hp
    exact congrArg Complex.re (hf.outside p hp)

open StressPair (pairLabels)
variable {J : Type} {r : J → ℕ} {t : J} {A : Kernels r} {ht : r t = 2} {δ : ℝ}

theorem shear (h : WightmanAxioms A) (ht : r t = 2) (hf : Positive (spinWindow δ) f) :
    let z := A (pairLabels ht false false) (OneRow.shearTest ht f)
    z.im = 0 ∧ 0 ≤ z.re ∧ (z.re = 0 ↔ Threshold ht A δ) := by
  change let z := OneRow.two ht A false false (OneRow.shearTest ht f)
         z.im = 0 ∧ 0 ≤ z.re ∧ (z.re = 0 ↔ Threshold ht A δ)
  rw [← OneRow.shear_formula h,spin_read h]
  let V := (theory h).space.vectors
  have ht' : ∀ i j, (theory h).A (stress ht i j) = stress ht i j :=
    fun _ _ => TensorLabels.hermitian _
  unfold Threshold SpinGap.Pilot.Wightman.FieldsOn.ScalarThreshold
  rw [probe_eq h ht, as_pair V (axioms h).covariant ht']
  exact detect (orbit_regular V (axioms h).covariant _) (spinWindow_open _) hf

theorem one (ht : r t = 2) (δ : ℝ) :
    ∃ F : JointTest 2, ∀ B : Kernels r, WightmanAxioms B →
      let z := B (pairLabels ht false false) F
      z.im = 0 ∧ 0 ≤ z.re ∧ (z = 0 ↔ Threshold ht B δ) := by
  obtain ⟨g,hg⟩ := exists_weight (spinWindow_open δ)
  refine ⟨OneRow.shearTest ht g,fun B h => ?_⟩
  obtain ⟨hi,hp,he⟩ := shear h ht hg
  exact ⟨hi,hp,(show _ = (0:ℂ) ↔ _ from
    ⟨fun hz => congrArg Complex.re hz,fun hz => Complex.ext hz hi⟩).trans he⟩

open SpinGap.Pilot.ChargeBoundary (NearZero)
open SpinGap.Pilot.Reeh (WaveTest Window)
variable {a : ℝ} {w : Window} {b : SpaceTest}

section Finite
variable [Fintype J]

def score (ht : r t = 2) (A : Kernels r) (w : Window) (b f : SpaceTest) : ℝ :=
  LocalLaw.residual ht A w b + (A (pairLabels ht false false) (OneRow.shearTest ht f)).re

theorem score_iff (h : WightmanAxioms A) (ha : 0 < a) (hw : Window.Fits a w)
    (hb : WaveTest (NearZero a) b) (hp : 0 < δ) (hf : Positive (spinWindow δ) f) :
    score ht A w b f = 0 ↔ Certified ht A δ := by
  obtain ⟨_,hn,he⟩ := shear h ht hf
  have hr : 0 ≤ LocalLaw.residual ht A w b := Finset.sum_nonneg fun _ _ => norm_nonneg _
  rw [score,add_eq_zero_iff_of_nonneg hr hn,LocalLaw.residual_iff h ha hw hb,he]
  exact ⟨fun ⟨hm,hs⟩ => ⟨hp,h,hm,hs⟩,fun u => ⟨u.tests,u.spin⟩⟩

theorem score_gap (ht : r t = 2) (ha : 0 < a) (hp : 0 < δ) :
    ∃ (w : Window) (b f : SpaceTest), Window.Fits a w ∧ WaveTest (NearZero a) b ∧
      Positive (spinWindow δ) f ∧
      ∀ B : Kernels r, ∀ N : Model (PC141.Tensor.Space r), Represents B N →
        score ht B w b f = 0 → Gap N δ := by
  obtain ⟨w,b,hw,hb⟩ := LocalLaw.exists_pair ha
  obtain ⟨f,hf⟩ := exists_weight (spinWindow_open δ)
  exact ⟨w,b,f,hw,hb,hf,fun _ _ h he =>
    ((score_iff h.axioms ha hw hb hp hf).mp he).gap h⟩
end Finite

variable {I : Type} {B : I → Kernels r} {L : Filter I}

theorem score_limit [Fintype J] (hv : WeakLimitThrough B L A 4)
    (ht : r t = 2) (w : Window) (b f : SpaceTest) :
    Tendsto (fun i => score ht (B i) w b f) L (𝓝 (score ht A w b f)) := by
  apply Tendsto.add
  · exact tendsto_finsetSum _ (fun j _ => (Stability.local_values hv ht w b j).norm)
  · exact Complex.continuous_re.continuousAt.tendsto.comp
      (hv (show 2 ≤ 4 by decide) (pairLabels ht false false) (OneRow.shearTest ht f))

/-- Each approximant may lack positivity at high orders, or even at
orders two and four. Only the limit has to be a Wightman theory. -/
theorem transfer [Fintype J] (h : WightmanAxioms A) (ha : 0 < a)
    (hw : Window.Fits a w) (hb : WaveTest (NearZero a) b) (hp : 0 < δ)
    (hf : Positive (spinWindow δ) f) (hv : WeakLimitThrough B L A 4)
    (hs : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in L, |score ht (B i) w b f| ≤ ε) :
    Certified ht A δ := by
  apply (score_iff h ha hw hb hp hf).mp
  by_contra hz
  have hpos := abs_pos.mpr hz
  obtain ⟨i,hi,hi'⟩ := ((hs _ (half_pos hpos)).and_eventually
    ((score_limit hv ht w b f).abs.eventually (lt_mem_nhds (half_lt_self hpos)))).exists
  exact (not_lt.mpr hi) hi'

open EuclideanStates
open Fields (Index)

theorem growing [L.NeBot] [Fintype J] {V : Windows (Index r)}
    {X D : Set H4} {q : SpaceTest}
    (hg : Growing B L) (hd : ∀ d, DiagonalTail B L d)
    (hd' : Dense D) (hu : IsOpen X) (hn : X.Nonempty) (hq : ∀ p, Reeh.response p q ≠ 0)
    (he : ShapeLimits.Observations B L q X D) (hc : FrequentCluster B L V)
    (ha : 0 < a) (hw : Window.Fits a w) (hb : WaveTest (NearZero a) b)
    (hp : 0 < δ) (hf : Positive (spinWindow δ) f)
    (hs : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in L, |score ht (B i) w b f| ≤ ε) :
    ∃! A : Kernels r, WeakLimit B L A ∧ Certified ht A δ := by
  obtain ⟨A,⟨h,hv⟩,_⟩ :=
    (ShapeLimits.reconstruction hg hd hd' hu hn hq).mp ⟨he,hc⟩
  exact ⟨A,⟨hv,transfer h ha hw hb hp hf (hv.through 4) hs⟩,fun _ u => WeakLimit.unique u.1 hv⟩

/-- The local residuals are positive linear readings on admissible data.
The norm in the previous formula can therefore be removed simultaneously
in every term. -/
theorem square_pos (h : WightmanAxioms A) {K : Type} [Fintype K]
    (p : K → ComponentList r) (c : K → ℂ) :
    squareNorm A p c = (‖squareNorm A p c‖ : ℂ) := by
  rw [LocalLaw.square_lift h]
  let V := (theory h).space.vectors
  have he : Reeh.squareTest (theory h) (liftList ∘ p) c =
      ⟪Reeh.vector V (liftList ∘ p) c,Reeh.vector V (liftList ∘ p) c⟫_ℂ := by
    simp only [Reeh.squareTest,Reeh.at_vacuum V,Cluster.dagger_twice]
    conv_rhs => lhs; rw [Reeh.vector]
    rw [sum_inner]
    simp only [inner_smul_left]
  rw [he,inner_self_eq_norm_sq_to_K]
  simp

theorem value_pos (h : WightmanAxioms A) (ht : r t = 2) (w : Window) (b : SpaceTest)
    (j : LocalLaw.Slot r) :
    LocalLaw.value ht A w b j = (‖LocalLaw.value ht A w b j‖ : ℂ) := by
  rcases j with ⟨i,j⟩ | j | j <;> exact square_pos h _ _

/-- Explicit arity makes the product vector space available. -/
abbrev Input (r : J → ℕ) :=
  (n : ℕ) → (Fin n → Index r) → JointTest n →L[ℂ] ℂ

def entry (r : J → ℕ) {n : ℕ} (i : Fin n → Index r) (F : JointTest n) :
    Input r →L[ℂ] ℂ where
  toFun B := B n i F
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    have hi : Continuous (fun B : Input r => B n i) :=
      (continuous_apply i).comp (continuous_apply n)
    exact (continuous_eval_const (F := JointTest n →L[ℂ] ℂ) F).comp hi

def quadratic {K : Type} [Fintype K] (p : K → ComponentList r) (c : K → ℂ) :
    Input r →L[ℂ] ℂ :=
  ∑ i, conj (c i) • ∑ j, c j •
    let l := adjointList (p i) ++ p j
    entry r (fun k => (l.get k).1) (product (fun k => (l.get k).2))

lemma quadratic_apply {K : Type} [Fintype K] (p : K → ComponentList r) (c : K → ℂ) :
    quadratic p c (@A) = squareNorm A p c := by
  simp only [quadratic,entry,sum_apply,smul_apply,smul_eq_mul]
  rfl

def local_entry (ht : r t = 2) (w : Window) (b : SpaceTest) :
    LocalLaw.Slot r → (Input r →L[ℂ] ℂ)
  | .inl (i,j) => quadratic (symmetryTerms ht i j b) ![1,-1]
  | .inr (.inl j) => quadratic (divergenceTerms ht j b)
      (fun i => (SpinGap.Polarization.sign i : ℂ))
  | .inr (.inr C) => quadratic (wardTerms (index ht 0 0) C w.test b) wardSigns

theorem local_entry_apply (ht : r t = 2) (w : Window) (b : SpaceTest)
    (j : LocalLaw.Slot r) :
    local_entry ht w b j (@A) = LocalLaw.value ht A w b j := by
  rcases j with ⟨i,j⟩ | j | j <;> exact quadratic_apply _ _

section Linear
variable [Fintype J]

def diagnostic (ht : r t = 2) (w : Window) (b f : SpaceTest) : Input r →L[ℂ] ℂ :=
  (∑ j, local_entry ht w b j) + entry r (pairLabels ht false false) (OneRow.shearTest ht f)

theorem diagnostic_apply (ht : r t = 2) (w : Window) (b f : SpaceTest) :
    diagnostic ht w b f (@A) =
      (∑ j, LocalLaw.value ht A w b j) + A (pairLabels ht false false) (OneRow.shearTest ht f) := by
  rw [diagnostic,add_apply,sum_apply]
  simp_rw [local_entry_apply]
  rfl

theorem positive (h : WightmanAxioms A) (ht : r t = 2) (w : Window) (b : SpaceTest)
    (hf : Positive (spinWindow δ) f) :
    diagnostic ht w b f (@A) = (score ht A w b f : ℂ) ∧ 0 ≤ score ht A w b f := by
  obtain ⟨hi,hp,_⟩ := shear h ht hf
  constructor
  · rw [diagnostic_apply,score,LocalLaw.residual,Complex.ofReal_add,Complex.ofReal_sum]
    exact congrArg₂ (·+·) (Finset.sum_congr rfl fun j _ => value_pos h ht w b j)
      (Complex.ext rfl hi)
  · exact add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) hp

theorem linear_iff (h : WightmanAxioms A) (ha : 0 < a) (hw : Window.Fits a w)
    (hb : WaveTest (NearZero a) b) (hp : 0 < δ) (hf : Positive (spinWindow δ) f) :
    diagnostic ht w b f (@A) = 0 ↔ Certified ht A δ := by
  rw [(positive h ht w b hf).1,Complex.ofReal_eq_zero,score_iff h ha hw hb hp hf]

/-- The functional is fixed in advance. Its zero set on the Wightman
class gives precisely the certified systems at this threshold. -/
theorem expose (ht : r t = 2) (hp : 0 < δ) :
    ∃ d : Input r →L[ℂ] ℂ, ∀ A : Kernels r, WightmanAxioms A →
      (d (@A)).im = 0 ∧ 0 ≤ (d (@A)).re ∧ (d (@A) = 0 ↔ Certified ht A δ) ∧
      (d (@A) = 0 → ∀ N : Model (PC141.Tensor.Space r), Represents A N → Gap N δ) := by
  obtain ⟨w,b,hw,hb⟩ := LocalLaw.exists_pair zero_lt_one
  obtain ⟨f,hf⟩ := exists_weight (spinWindow_open δ)
  refine ⟨diagnostic ht w b f,fun A h => ?_⟩
  obtain ⟨he,hn⟩ := positive h ht w b hf
  have hi := linear_iff (ht := ht) h zero_lt_one hw hb hp hf
  exact ⟨by rw [he,Complex.ofReal_im],by rwa [he,Complex.ofReal_re],hi,fun hz _ m => (hi.mp hz).gap m⟩

end Linear

section Weak
variable [Fintype J]

theorem linear_limit (hv : WeakLimitThrough B L A 4)
    (ht : r t = 2) (w : Window) (b f : SpaceTest) :
    Tendsto (fun i => diagnostic ht w b f (@B i)) L (𝓝 (diagnostic ht w b f (@A))) := by
  simp_rw [diagnostic_apply]
  exact (tendsto_finsetSum _ (fun j _ => Stability.local_values hv ht w b j)).add
    (hv (show 2 ≤ 4 by decide) _ _)

/-- A one-sided upper test is sufficient. Positivity is used only in
the limit and is not required of the input numbers. -/
theorem liminf (h : WightmanAxioms A) (ha : 0 < a) (hw : Window.Fits a w)
    (hb : WaveTest (NearZero a) b) (hp : 0 < δ) (hf : Positive (spinWindow δ) f)
    (hv : WeakLimitThrough B L A 4)
    (hs : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in L, (diagnostic ht w b f (@B i)).re ≤ ε) :
    Certified ht A δ := by
  apply (score_iff h ha hw hb hp hf).mp
  obtain ⟨he,hn⟩ := positive h ht w b hf
  by_contra hz
  have hp' : 0 < score ht A w b f := lt_of_le_of_ne hn (Ne.symm hz)
  have hw' : Tendsto (fun i => (diagnostic ht w b f (@B i)).re) L (𝓝 (score ht A w b f)) := by
    have ht' := Complex.continuous_re.continuousAt.tendsto.comp (linear_limit hv ht w b f)
    rw [he,Complex.ofReal_re] at ht'
    exact ht'
  obtain ⟨i,hi,hi'⟩ := ((hs _ (half_pos hp')).and_eventually
    (hw'.eventually (lt_mem_nhds (half_lt_self hp')))).exists
  exact (not_lt.mpr hi) hi'

variable {P : Type} [TopologicalSpace P] [MeasurableSpace P]
    {ν : Measure P} [ν.IsOpenPosMeasure] {Z : P → Kernels r}

/-- No common Hilbert space is needed. Only the scalar reading has to
be integrable and continuous in the phase parameter. -/
theorem phases (h : ∀ i, WightmanAxioms (Z i)) (ha : 0 < a) (hw : Window.Fits a w)
    (hb : WaveTest (NearZero a) b) (hp : 0 < δ) (hf : Positive (spinWindow δ) f)
    (hc : Continuous fun i => (diagnostic ht w b f (@Z i)).re)
    (hi : Integrable (fun i => (diagnostic ht w b f (@Z i)).re) ν) :
    (∫ i, (diagnostic ht w b f (@Z i)).re ∂ν) = 0 ↔ ∀ i, Certified ht (Z i) δ := by
  have he (i : P) : (diagnostic ht w b f (@Z i)).re = score ht (Z i) w b f :=
    congrArg Complex.re (positive (h i) ht w b hf).1
  have hn : 0 ≤ (fun i => (diagnostic ht w b f (@Z i)).re) :=
    fun i => (positive (h i) ht w b hf).2.trans_eq (he i).symm
  rw [integral_eq_zero_iff_of_nonneg hn hi]
  constructor
  · intro hz i
    apply (score_iff (h i) ha hw hb hp hf).mp
    exact (he i).symm.trans (congrFun (Measure.eq_of_ae_eq hz hc continuous_const) i)
  · intro h'
    exact ae_of_all _ fun i => (he i).trans ((score_iff (h i) ha hw hb hp hf).mpr (h' i))

end Weak

end PC141.Observations.SingleWindow
