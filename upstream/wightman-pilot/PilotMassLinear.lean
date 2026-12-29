module

public import PilotNullResult
public import TensorWightman.Fields

@[expose] public section

/-! Extend the infinitesimal boost identities by linearity and
commutators to every simple Lorentz generator. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Mass
open Profile Lie
open Flux (Ix)
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {p : Y → Four}
    {T : Y → Lie.Tensor} {f : Four → ℝ}

export TensorWightman.QFT.Mass (m_comm)
lemma m_add (u v w : Four) : mink (u+v) w = mink u w + mink v w := by
  simp only [mink,Prod.fst_add,Prod.snd_add,dot_swap _ w.2,dot_add']
  ring
lemma m_add' (u v w : Four) : mink u (v+w) = mink u v + mink u w := by
  rw [m_comm,m_add,m_comm v,m_comm w]
lemma m_scale (a : ℝ) (u v : Four) : mink (a • u) v = a * mink u v := by
  simp only [mink,Prod.smul_fst,Prod.smul_snd,dot_scal,smul_eq_mul]
  ring
lemma m_scale' (a : ℝ) (u v : Four) : mink u (a • v) = a * mink u v := by
  rw [m_comm,m_scale,m_comm]

def dual (u : Four) : Four →L[ℝ] ℝ := LinearMap.toContinuousLinearMap {
  toFun := fun p => mink p u
  map_add' := fun _ _ => m_add _ _ _
  map_smul' := fun _ _ => m_scale _ _ _ }
lemma dual_apply (u p : Four) : dual u p = mink p u := rfl

def L (u v : Four) : Lie.Field := (dual u).smulRight v - (dual v).smulRight u
lemma L_apply (u v p : Four) : L u v p = mink p u • v - mink p v • u := rfl

omit [MeasurableSpace Y] in
lemma act_add (T : Y → Lie.Tensor) (A B : Lie.Field) (u v w z : Four) (x : Y) :
    act T (A+B) u v w z x = act T A u v w z x + act T B u v w z x := by
  simp only [act,density,M,add_apply,map_add,LinearMap.add_apply,
    inner_add_left,inner_add_right]
  ring

omit [MeasurableSpace Y] in
lemma act_scale (T : Y → Lie.Tensor) (c : ℝ) (A : Lie.Field) (u v w z : Four) (x : Y) :
    act T (c • A) u v w z x = c * act T A u v w z x := by
  simp only [act,density,M,smul_apply,_root_.map_smul,LinearMap.smul_apply,
    real_inner_smul_left,real_inner_smul_right]
  ring

variable {A B : Lie.Field}

lemma inf_add (h : Regular μ p T) (ha : Lie.Inf μ p T A) (hb : Lie.Inf μ p T B) :
    Lie.Inf μ p T (A+B) := by
  intro u v w z
  refine ⟨regular_act h _ _ _ _ _,fun f hf => ?_⟩
  have e (x : Y) : integrand p (X (A+B) f) (density T u v w z) x =
      integrand p (X A f) (density T u v w z) x +
        integrand p (X B f) (density T u v w z) x := by
    rw [integrand,integrand,integrand,X,X,X,add_apply,map_add,add_mul]
  have ha' := ha u v w z
  have hb' := hb u v w z
  rw [show act T (A+B) u v w z = _ from funext (act_add T A B u v w z),
    avg_add (ha'.1 f hf) (hb'.1 f hf),ha'.2 _ hf,hb'.2 _ hf]
  unfold avg
  rw [← integral_add (h u v w z _ (hf.act A)) (h u v w z _ (hf.act B))]
  exact integral_congr_ae (ae_of_all _ fun _ => (e _).symm)

lemma inf_scale (h : Regular μ p T) (ha : Lie.Inf μ p T A) (c : ℝ) :
    Lie.Inf μ p T (c • A) := by
  intro u v w z
  refine ⟨regular_act h _ _ _ _ _,fun f hf => ?_⟩
  have he := congrArg (fun a => c*a) ((ha u v w z).2 f hf)
  simp only [avg,← integral_const_mul,integrand] at he
  simp only [avg,integrand,act_scale,X,smul_apply,_root_.map_smul,smul_eq_mul,
    mul_left_comm,mul_comm] at he ⊢
  exact he

lemma inf_flip (h : Regular μ p T) {u v : Four} (hu : Lie.Inf μ p T (L u v)) :
    Lie.Inf μ p T (L v u) := by
  have hl : L v u = (-1 : ℝ) • L u v := by
    apply ContinuousLinearMap.ext
    intro x
    rw [smul_apply,neg_one_smul,L_apply,L_apply,neg_sub]
  rw [hl]
  exact inf_scale h hu (-1)

lemma L_add (u v w : Four) : L (u+v) w = L u w + L v w := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [L_apply,add_apply,m_add',add_smul,smul_add]
  abel

lemma L_scale (c : ℝ) (u w : Four) : L (c • u) w = c • L u w := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [L_apply,smul_apply,m_scale',smul_sub,smul_smul,mul_comm]

lemma L_E : L e e = 0 := sub_self _

lemma m_dir (i : J) (x : Four) : mink x (v i) = -coord i x := by
  simp [mink,v,coord,dot_swap x.2]

lemma L_K (i : J) : L e (v i) = Lie.K i := by
  apply ContinuousLinearMap.ext
  intro x
  rw [L_apply,Lie.energy,m_dir,neg_smul,sub_neg_eq_add,add_comm,K_vec]

lemma L_R (i j : J) : L (v i) (v j) = R i j := by
  apply ContinuousLinearMap.ext
  intro x
  rw [L_apply,m_dir,m_dir,neg_smul,neg_smul,neg_sub_neg,R_vec]

lemma span_left (h : Regular μ p T) {w : Four} (he : Lie.Inf μ p T (L e w))
    (hv : ∀ i, Lie.Inf μ p T (L (v i) w)) (u : Four) : Lie.Inf μ p T (L u w) := by
  rw [split_four u,Fin.sum_univ_three]
  simp only [L_add,L_scale]
  exact inf_add h (inf_scale h he _) (inf_add h (inf_add h (inf_scale h (hv 0) _)
    (inf_scale h (hv 1) _)) (inf_scale h (hv 2) _))

theorem span (h : Regular μ p T) (hb : ∀ i, Lie.Inf μ p T (K i)) (u w : Four) :
    Lie.Inf μ p T (L u w) := by
  apply span_left h
  · apply inf_flip h
    apply span_left h
    · rw [L_E]
      simpa using! inf_scale h (hb 0) 0
    · intro i
      apply inf_flip h
      rw [L_K]
      exact hb i
  · intro i
    apply inf_flip h
    apply span_left h
    · rw [L_K]
      exact hb _
    · intro j
      rw [L_R]
      exact commutator h hb _ _

def S (u v w q : Four) : Lie.Field :=
  mink q w • L u v + mink q u • L v w + mink q v • L w u

lemma stabilizes (u v w q : Four) : S u v w q q = 0 := by
  simp only [S,add_apply,smul_apply,L_apply,smul_sub,
    smul_smul,mul_comm]
  abel

def DX (u v w : Four) (f : Four → ℝ) := X (L u v) (fun q => f q * dual w q)

lemma X_dual (u v w q : Four) :
    X (L u v) (dual w) q = mink q u * mink v w - mink q v * mink u w := by
  unfold X
  rw [(dual w).hasFDerivAt.fderiv,L_apply,map_sub,_root_.map_smul,_root_.map_smul]
  rfl

lemma divergence (hf : Good f) (u v w q : Four) :
    DX u v w f q + DX v w u f q + DX w u v f q = 0 := by
  have h := congrArg (fderiv ℝ f q) (stabilizes u v w q)
  simp only [S,add_apply,smul_apply,
    map_add,_root_.map_smul,smul_eq_mul,map_zero] at h
  unfold DX
  rw [X_mul _ hf.smooth (dual w).contDiff, X_mul _ hf.smooth (dual u).contDiff,
    X_mul _ hf.smooth (dual v).contDiff,X_dual,X_dual,X_dual]
  simp only [dual_apply,X]
  rw [m_comm w v,m_comm w u,m_comm v u]
  linear_combination h

theorem fix (h : Regular μ p T) (hb : ∀ i, Lie.Inf μ p T (K i)) (u v w a b c d : Four) :
    Vanish μ p (fun x => act T (S u v w (p x)) a b c d x) := by
  let t := density T a b c d
  let B (u v w : Four) := fun x => dual w (p x) * act T (L u v) a b c d x
  intro f hf
  have i (u v w : Four) : Integrable (integrand p f (B u v w)) μ :=
    ((span h hb u v a b c d).1.mul (dual w).contDiff) _ hf
  have j (u v w : Four) : Integrable (integrand p (DX u v w f) t) μ :=
    h a b c d _ ((hf.times (dual w).contDiff).act _)
  have e (u v w : Four) : avg μ p f (B u v w) = avg μ p (DX u v w f) t := by
    dsimp only [B]
    rw [avg_mul]
    exact (span h hb u v a b c d).2 _ (hf.times (dual w).contDiff)
  have k : Integrable (integrand p f (fun x => B u v w x + B v w u x)) μ :=
    ((i _ _ _).add (i _ _ _)).congr (ae_of_all _ fun _ => (mul_add _ _ _).symm)
  have eq : (fun x => act T (S u v w (p x)) a b c d x) =
      (fun x => B u v w x + B v w u x + B w u v x) := by
    funext x
    simp only [S,act_add,act_scale,B,dual_apply]
  rw [eq]
  refine ⟨(k.add (i _ _ _)).congr (ae_of_all _ fun _ => (mul_add _ _ _).symm),?_⟩
  rw [avg_add k (i _ _ _),avg_add (i _ _ _) (i _ _ _),e,e,e]
  unfold avg
  rw [← integral_add (j u v w) (j v w u),
    ← integral_add (f := fun x => integrand p (DX u v w f) t x + integrand p (DX v w u f) t x)
      ((j u v w).add (j v w u)) (j w u v)]
  apply integral_eq_zero_of_ae
  filter_upwards with x
  simp only [integrand,← add_mul,divergence hf,zero_mul,Pi.zero_apply]

end SpinGap.Pilot.Mass
