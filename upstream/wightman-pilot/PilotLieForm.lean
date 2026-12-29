module

public import PilotLieWeak

@[expose] public section

/-! The Lie bracket acts in all four tensor slots. A pair of infinitesimal
boost laws supplies spatial rotations with the right sign. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Lie
open Profile Pairing

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {p : Y → Four}
abbrev Tensor := Four →ₗ[ℝ] Four →ₗ[ℝ] ℂ

def M (t : Tensor) (u v w z : Four) := ⟪t u v,t w z⟫_ℝ
variable {T : Y → Tensor}
def density (T : Y → Tensor) (u v w z : Four) (x : Y) := M (T x) u v w z
def act (T : Y → Tensor) (A : Field) (u v w z : Four) (x : Y) :=
  density T (A u) v w z x + density T u (A v) w z x +
  density T u v (A w) z x + density T u v w (A z) x

def Regular (μ : Measure Y) (p : Y → Four) (T : Y → Tensor) :=
  ∀ u v w z, Testable μ p (density T u v w z)
def Inf (μ : Measure Y) (p : Y → Four) (T : Y → Tensor) (A : Field) :=
  ∀ u v w z, Identity μ p A (density T u v w z) (act T A u v w z)

lemma regular_act (h : Regular μ p T) (A : Field) (u v w z : Four) :
    Testable μ p (act T A u v w z) :=
  (((h _ _ _ _).add (h _ _ _ _)).add (h _ _ _ _)).add (h _ _ _ _)

lemma four_add {a b c d : Y → ℝ} (ha : Testable μ p a) (hb : Testable μ p b)
    (hc : Testable μ p c) (hd : Testable μ p d) {f : Four → ℝ} (hf : Good f) :
    avg μ p f (fun x => a x + b x + c x + d x) =
    avg μ p f a + avg μ p f b + avg μ p f c + avg μ p f d := by
  rw [avg_add (((ha.add hb).add hc) f hf) (hd f hf),avg_add ((ha.add hb) f hf) (hc f hf),
    avg_add (ha f hf) (hb f hf)]

def twice (T : Y → Tensor) (A B : Field) (u v w z : Four) (x : Y) :=
  act T A (B u) v w z x + act T A u (B v) w z x +
    act T A u v (B w) z x + act T A u v w (B z) x

lemma regular_twice (h : Regular μ p T) (A B : Field) (u v w z : Four) :
    Testable μ p (twice T A B u v w z) :=
  (((regular_act h A _ _ _ _).add (regular_act h A _ _ _ _)).add
    (regular_act h A _ _ _ _)).add (regular_act h A _ _ _ _)

lemma twice_apply (h : Regular μ p T) {A B : Field}
    (ha : Inf μ p T A) (hb : Inf μ p T B) {f : Four → ℝ} (hf : Good f)
    (u v w z : Four) :
    avg μ p f (twice T A B u v w z) =
      avg μ p (X B (X A f)) (density T u v w z) := by
  have ht := hf.act A
  rw [← (hb u v w z).2 _ ht]
  unfold twice
  rw [four_add (regular_act h A (B u) v w z) (regular_act h A u (B v) w z)
    (regular_act h A u v (B w) z) (regular_act h A u v w (B z)) hf]
  rw [(ha _ _ _ _).2 _ hf,(ha _ _ _ _).2 _ hf,(ha _ _ _ _).2 _ hf,(ha _ _ _ _).2 _ hf]
  exact (four_add (h _ _ _ _) (h _ _ _ _) (h _ _ _ _) (h _ _ _ _) ht).symm

omit [MeasurableSpace Y] in
lemma twice_sub (T : Y → Tensor) (j i : J) (u v w z : Four) (x : Y) :
    act T (R j i) u v w z x =
      twice T (K j) (K i) u v w z x - twice T (K i) (K j) u v w z x := by
  simp only [twice,act,density,M,R,sub_apply,ContinuousLinearMap.comp_apply,
    map_sub,LinearMap.sub_apply,inner_sub_left,inner_sub_right]
  abel

theorem commutator (h : Regular μ p T) (hb : ∀ i, Inf μ p T (K i)) (j i : J) :
    Inf μ p T (R j i) := by
  intro u v w z
  refine ⟨regular_act h _ _ _ _ _,fun f hf => ?_⟩
  have he : avg μ p (X (R j i) f) (density T u v w z) =
      avg μ p (X (K i) (X (K j) f)) (density T u v w z) -
        avg μ p (X (K j) (X (K i) f)) (density T u v w z) := by
    unfold avg
    rw [← integral_sub (h _ _ _ _ _ ((hf.act (K j)).act (K i)))
      (h _ _ _ _ _ ((hf.act (K i)).act (K j)))]
    apply integral_congr_ae
    filter_upwards with x
    rw [integrand,integrand,integrand,← bracket hf,sub_mul]
  rw [he,← twice_apply h (hb j) (hb i) hf,← twice_apply h (hb i) (hb j) hf]
  unfold avg
  rw [← integral_sub (regular_twice h _ _ _ _ _ _ _ hf)
    (regular_twice h _ _ _ _ _ _ _ hf)]
  apply integral_congr_ae
  filter_upwards with x
  rw [integrand,integrand,integrand,twice_sub,mul_sub]

/-- The generator acts on the tensor at fixed momentum. -/
def op (j : J) (q : Four) : Field :=
  ∑ i : J, (c i j q • K i + d i q • R j i)

lemma op_apply (j : J) (q u : Four) : op j q u = N j q u := by
  simp only [op,sum_apply,add_apply,
    smul_apply,← expansion]

omit [MeasurableSpace Y] in
lemma act_expansion (T : Y → Tensor) (j : J) (q u v w z : Four) (x : Y) :
    act T (op j q) u v w z x =
      ∑ i : J, (c i j q * act T (K i) u v w z x + d i q * act T (R j i) u v w z x) := by
  simp only [act,density,M,op,sum_apply,add_apply,
    smul_apply,map_sum,map_add,_root_.map_smul,
    LinearMap.sum_apply,LinearMap.add_apply,LinearMap.smul_apply,sum_inner,inner_sum,
    inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem invariant (hp : ∀ᵐ x ∂μ, mink (p x) (p x) = 0)
    (h : Regular μ p T) (hb : ∀ i, Inf μ p T (K i)) (j : J) (u v w z : Four) :
    Vanish μ p (fun x => act T (op j (p x)) u v w z x) := by
  apply (weak_null hp (h u v w z) j (fun i => hb i u v w z)
    (fun i => commutator h hb j i u v w z)).congr
  exact ae_of_all _ fun x => (act_expansion T j (p x) u v w z x).symm

def Fixed (μ : Measure Y) (p : Y → Four) (T : Y → Tensor) (j : J) :=
  ∀ u v w z, Vanish μ p (fun x => act T (op j (p x)) u v w z x)
variable {j : J}

lemma Fixed.third (h : Fixed μ p T j) (u v z : Four) :
    Vanish μ p (fun x => act T (op j (p x)) u v (K j (p x)) z x) := by
  apply insert (B := fun x w => act T (op j (p x)) u v w z x) j (fun w => h u v w z)
  intro x a b u v
  simp only [act,density,M,map_add,_root_.map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    inner_add_right,real_inner_smul_right]
  ring

lemma Fixed.lastTwo (h : Fixed μ p T j) (u v : Four) :
    Vanish μ p (fun x => act T (op j (p x)) u v (K j (p x)) (K j (p x)) x) := by
  apply insert (B := fun x z => act T (op j (p x)) u v (K j (p x)) z x) j
    (fun z => h.third u v z)
  intro x a b u v
  simp only [act,density,M,map_add,_root_.map_smul,
    inner_add_right,real_inner_smul_right]
  ring

lemma Fixed.lastThree (h : Fixed μ p T j) (u : Four) :
    Vanish μ p (fun x => act T (op j (p x)) u (K j (p x)) (K j (p x)) (K j (p x)) x) := by
  apply insert (B := fun x v => act T (op j (p x)) u v (K j (p x)) (K j (p x)) x) j
    (fun v => h.lastTwo u v)
  intro x a b u v
  simp only [act,density,M,map_add,_root_.map_smul,
    inner_add_left,real_inner_smul_left]
  ring

def transverse (p : Four) (t : Tensor) := (∀ u v, t u v = t v u) ∧ (∀ u, t p u = 0)

lemma transverse.action {q : Four} {t : Tensor} (ht : transverse q t) (j : J) (u v : Four) :
    t (op j q u) v = -(mink q u) • t (K j q) v := by
  rw [op_apply,N,map_sub,_root_.map_smul,_root_.map_smul,LinearMap.sub_apply,
    LinearMap.smul_apply,LinearMap.smul_apply,ht.2,smul_zero,zero_sub,neg_smul]

lemma energy (q : Four) : mink q e = q.1 := by simp [mink,dot,e]

omit [MeasurableSpace Y] in
lemma form_action {q : Four} {T : Y → Tensor} {x : Y}
    (ht : transverse q (T x)) (j : J) (u v w z : Four) :
    -act T (op j q) u v w z x =
      mink q u * ⟪T x (K j q) v,T x w z⟫_ℝ +
      mink q v * ⟪T x (K j q) u,T x w z⟫_ℝ +
      mink q w * ⟪T x u v,T x (K j q) z⟫_ℝ +
      mink q z * ⟪T x u v,T x (K j q) w⟫_ℝ := by
  unfold act density M
  rw [ht.1 u (op j q v),ht.1 w (op j q z),ht.action,ht.action,ht.action,ht.action,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right]
  ring

lemma Vanish.square {w : Y → ℝ} (hw : Vanish μ p w) {g : Y → ℂ}
    (hp : ∀ᵐ x ∂μ, p x ∈ cone)
    (he : ∀ᵐ x ∂μ, -w x = (p x).1 * ‖g x‖^2) :
    ∀ᵐ x ∂μ, p x ≠ 0 → g x = 0 := by
  have hv : Vanish μ p (fun x => (p x).1 * ‖g x‖^2) := by
    apply (hw.mul (g := fun _ => -1) contDiff_const).congr
    filter_upwards [he] with x hx
    rw [neg_one_mul,hx]
  have hz := hv.nonneg (by
    filter_upwards [hp] with x hx
    exact mul_nonneg hx.1 (sq_nonneg _))
  filter_upwards [hz,hp] with x hz' hx
  intro hn
  have h₀ : (p x).1 ≠ 0 := fun h => hn (cone_tip hx.2 h)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz').resolve_left h₀))

theorem Fixed.kill (h : Fixed μ p T j)
    (hp : ∀ᵐ x ∂μ, p x ∈ cone) (ht : ∀ᵐ x ∂μ, transverse (p x) (T x))
    (u : Four) : ∀ᵐ x ∂μ, T x (K j (p x)) u = 0 := by
  have h₁ : ∀ᵐ x ∂μ, T x (K j (p x)) (K j (p x)) = 0 := by
    have h₁' := (h.lastThree e).square (g := fun x => T x (K j (p x)) (K j (p x))) hp (by
      filter_upwards [ht] with x htx
      rw [form_action htx,energy,mink_dir',real_inner_self_eq_norm_sq]
      ring)
    filter_upwards [h₁'] with x hx
    by_cases h : p x = 0
    · simp [h]
    · exact hx h
  have h₂ : ∀ᵐ x ∂μ, T x (K j (p x)) e = 0 := by
    have h₂' := ((h.third e e e).mul (g := fun _ => 1/2) contDiff_const).square
      (g := fun x => T x (K j (p x)) e) hp (by
        filter_upwards [ht,h₁] with x htx htx'
        rw [← mul_neg,form_action htx,energy,mink_dir',htx',inner_zero_right,
          real_inner_self_eq_norm_sq]
        ring)
    filter_upwards [h₂'] with x hx
    by_cases h : p x = 0
    · simp [h]
    · exact hx h
  have h₃ := (h.third e u u).square (g := fun x => T x (K j (p x)) u) hp (by
    filter_upwards [ht,h₁,h₂] with x htx htx' htx''
    rw [form_action htx,energy,mink_dir',htx',htx'',inner_zero_right,inner_zero_left,
      real_inner_self_eq_norm_sq]
    ring)
  filter_upwards [h₃] with x hx
  by_cases h : p x = 0
  · simp [h]
  · exact hx h

end SpinGap.Pilot.Lie
