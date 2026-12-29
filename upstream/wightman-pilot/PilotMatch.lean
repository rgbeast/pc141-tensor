module

public import PilotFull

@[expose] public section

/-! Equality of positive momentum laws on two different momentum maps.
The pullback argument retains all multiplicities in each measure. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Mass
open Profile Lie
open Flux (Ix)
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {p : Y → Four}
    {T : Y → Lie.Tensor} {f : Four → ℝ}

variable {q : Y → Four} {w z u v : Y → ℝ}

lemma left_emb : MeasurableEmbedding (@Sum.inl Y Y) :=
  ⟨Sum.inl_injective,measurable_inl,fun _ h => measurableSet_inl_image.mpr h⟩
lemma right_emb : MeasurableEmbedding (@Sum.inr Y Y) :=
  ⟨Sum.inr_injective,measurable_inr,fun _ h => measurableSet_inr_image.mpr h⟩

def two (μ : Measure Y) : Measure (Y ⊕ Y) := μ.map Sum.inl + μ.map Sum.inr

def Match (μ : Measure Y) (p q : Y → Four) (w z : Y → ℝ) :=
  Vanish (two μ) (Sum.elim p q) (Sum.elim w (fun x => -z x))

lemma compare (hw : Testable μ p w) (hz : Testable μ q z)
    (h : ∀ f, Good f → avg μ p f w = avg μ q f z) :
    Match μ p q w z := by
  intro f hf
  let r := integrand (Sum.elim p q) f (Sum.elim w (fun x => -z x))
  have hl : Integrable r (μ.map Sum.inl) := left_emb.integrable_map_iff.mpr (hw _ hf)
  have hr : Integrable r (μ.map Sum.inr) := by
    apply right_emb.integrable_map_iff.mpr
    apply (hz _ hf).neg.congr
    filter_upwards with x
    exact (mul_neg _ _).symm
  refine ⟨hl.add_measure hr,?_⟩
  change (∫ x, r x ∂(μ.map Sum.inl + μ.map Sum.inr)) = 0
  rw [integral_add_measure hl hr,left_emb.integral_map,right_emb.integral_map]
  have he : (fun x => r (Sum.inr x)) = fun x => - integrand q f z x := by
    funext x
    exact mul_neg _ _
  rw [he,integral_neg]
  rw [← sub_eq_add_neg]
  exact sub_eq_zero.mpr (h f hf)

lemma split_integral {B : Set Four} (hp : Measurable p) (hq : Measurable q)
    (hB : MeasurableSet B) (k : Y ⊕ Y → ℝ≥0∞) :
    (∫⁻ x in (Sum.elim p q) ⁻¹' B, k x ∂two μ) =
      (∫⁻ x in p ⁻¹' B, k (Sum.inl x) ∂μ) + ∫⁻ x in q ⁻¹' B, k (Sum.inr x) ∂μ := by
  have hm := hp.sumElim hq hB
  rw [two,Measure.restrict_add,lintegral_add_measure,Measure.restrict_map measurable_inl hm,
    Measure.restrict_map measurable_inr hm,left_emb.lintegral_map,right_emb.lintegral_map]
  rfl

lemma Match.equal (h : Match μ p q w z) (hp : Measurable p) (hq : Measurable q)
    (hw : ∀ x, 0 ≤ w x) (hz : ∀ x, 0 ≤ z x) {B : Set Four} (hB : MeasurableSet B) :
    (∫⁻ x in p ⁻¹' B, ENNReal.ofReal (w x) ∂μ) =
      ∫⁻ x in q ⁻¹' B, ENNReal.ofReal (z x) ∂μ := by
  have he := congrArg (fun ν : Measure Four => ν B) (balance (hp.sumElim hq) h)
  rw [weighted_apply (hp.sumElim hq) hB,weighted_apply (hp.sumElim hq) hB,
    split_integral hp hq hB,split_integral hp hq hB] at he
  simpa only [Sum.elim_inl,Sum.elim_inr,neg_neg,ENNReal.ofReal_of_nonpos (neg_nonpos.mpr (hw _)),
    ENNReal.ofReal_of_nonpos (neg_nonpos.mpr (hz _)),lintegral_zero,add_zero,zero_add] using! he

def Lin (B : Y → Four → ℝ) := ∀ x, (∀ u v, B x (u+v) = B x u + B x v) ∧
  (∀ (r : ℝ) v, B x (r • v) = r * B x v)

omit [MeasurableSpace Y] in
lemma lin_left (T : Y → Lie.Tensor) (A : Lie.Field) (b : Four) (c : Y → Four) (d : Four) :
    Lin (fun x u => M (T x) (A u) b (c x) d) := by
  intro x
  constructor
  · intro u v
    simp only [M,map_add,LinearMap.add_apply,inner_add_left]
  · intro r v
    simp only [M,_root_.map_smul,LinearMap.smul_apply,real_inner_smul_left]
omit [MeasurableSpace Y] in
lemma lin_right (T : Y → Lie.Tensor) (A : Lie.Field) (a b d : Four) :
    Lin (fun x u => M (T x) a b (A u) d) := by
  intro x
  constructor
  · intro u v
    simp only [M,map_add,LinearMap.add_apply,inner_add_right]
  · intro r v
    simp only [M,_root_.map_smul,LinearMap.smul_apply,real_inner_smul_right]

lemma match_insert (hp : Measurable p) (hq : Measurable q) {r : Four → Four} (hr : Continuous r)
    {L R : Y → Four → ℝ} (hL : Lin L) (hR : Lin R)
    (h : ∀ u, Match μ p q (fun x => L x u) (fun x => R x u)) :
    Match μ p q (fun x => L x (r (p x))) (fun x => R x (r (q x))) := by
  let C (x : Y ⊕ Y) (u : Four) := Sum.elim (fun y => L y u) (fun y => -R y u) x
  have hm := insert_cont (hp.sumElim hq) hr (B := C) (μ := two μ)
    (fun u => h u)
  have he : (fun x => C x (r (Sum.elim p q x))) =
      Sum.elim (fun x => L x (r (p x))) (fun x => -R x (r (q x))) := by
    funext x
    cases x <;> rfl
  unfold Match
  rw [← he]
  apply hm
  · rintro (x|x) u v
    · exact (hL x).1 _ _
    simp only [C,Sum.elim_inr,(hR x).1,neg_add]
  · rintro (x|x) a v
    · exact (hL x).2 _ _
    simp only [C,Sum.elim_inr,(hR x).2,mul_neg]

def Carries (μ : Measure Y) (p : Y → Four) (T : Y → Lie.Tensor) (b : Space3) :=
  ∀ u v w z, Match μ (boost b ∘ p) p
    (density T (boost (-b) u) (boost (-b) v) (boost (-b) w) (boost (-b) z))
    (density T u v w z)

lemma Carries.diagonal {b : Space3} (h : Carries μ p T b)
    (hp : Measurable p) {a : Four → Four} (ha : Continuous a) (c : Four) {S : Set Four}
    (hS : MeasurableSet S) :
    (∫⁻ x in (boost b ∘ p) ⁻¹' S, ENNReal.ofReal
      (‖T x (boost (-b) (a (boost b (p x)))) (boost (-b) c)‖^2) ∂μ) =
    ∫⁻ x in p ⁻¹' S, ENNReal.ofReal (‖T x (a (p x)) c‖^2) ∂μ := by
  let k := B (-b)
  let i := ContinuousLinearMap.id ℝ Four
  have hq := (continuous_boost b).measurable.comp hp
  have he := match_insert hq hp ha
    (lin_left T k (k c) (fun x => k (a (boost b (p x)))) (k c))
    (lin_left T i c (fun x => a (p x)) c) (μ := μ)
    (fun u => match_insert hq hp ha
      (lin_right T k (k u) (k c) (k c)) (lin_right T i u c c) (fun v => h u c v c))
  simp only [M,k,i,B_apply,ContinuousLinearMap.id_apply,real_inner_self_eq_norm_sq,comp_apply] at he
  exact he.equal hq hp (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) hS

end SpinGap.Pilot.Mass
