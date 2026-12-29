module

public import PilotLieFlow

@[expose] public section

/-! Infinitesimal covariance on the null shell as a consequence of
finite, real Lorentz covariance of the four-slot bilinear form. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Lie
open Profile Pairing

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {p : Y → Four}
    {f g : Four → ℝ} {w z : Y → ℝ}

variable {T : Y → Tensor}

def W (μ : Measure Y) (p : Y → Four) (T : Y → Tensor) (f : Four → ℝ)
    (u v w z : Four) := avg μ p f (density T u v w z)

def Covariant (μ : Measure Y) (p : Y → Four) (T : Y → Tensor) :=
  ∀ (i : J) (a : ℝ) (f : Four → ℝ), Good f → ∀ u v w z,
    W μ p T (f ∘ flow i a) u v w z =
    W μ p T f (flow i a u) (flow i a v) (flow i a w) (flow i a z)

lemma avg_linear {v : Y → ℝ} {a b : ℝ} (hw : Integrable (integrand p f w) μ)
    (hz : Integrable (integrand p f z) μ) (hv : ∀ x, v x = a * w x + b * z x) :
    avg μ p f v = a * avg μ p f w + b * avg μ p f z := by
  unfold avg
  rw [← integral_const_mul,← integral_const_mul,← integral_add (hw.const_mul a) (hz.const_mul b)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [integrand,hv]
  ring

def Linear (g : Four → ℝ) := ∀ (a b : ℝ) (x y : Four), g (a • x + b • y) = a * g x + b * g y

def plane (i : J) (q : Four) : Four := (q.1,coord i q • dir i)
lemma flow_exp (i : J) (t : ℝ) (q : Four) :
    flow i t q = (1:ℝ) • q + ((Real.cosh t - 1) • plane i q + Real.sinh t • K i q) := by
  rw [one_smul]
  apply Prod.ext
  · rw [time_flow]
    simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul,plane,K_time]
    ring
  · rw [space_flow]
    simp only [Prod.snd_add,Prod.smul_snd,plane,K_apply,smul_smul,add_smul]

/-- Differentiate the next slot of a tensor-valued orbit, retaining the
scalar derivatives already established on the preceding slots. -/
lemma step (i : J) (q : Four) {G : ℝ → Four → ℝ} {G' : Four → ℝ}
    (h : ∀ t, Linear (G t)) (d : ∀ y, HasDerivAt (fun t => G t y) (G' y) 0) :
    HasDerivAt (fun t => G t (flow i t q)) (G' q + G 0 (K i q)) 0 := by
  have he (t : ℝ) : G t (flow i t q) = G t q +
      ((Real.cosh t - 1) * G t (plane i q) + Real.sinh t * G t (K i q)) := by
    have add (x y : Four) : G t (x+y) = G t x + G t y := by simpa using! h t 1 1 x y
    rw [flow_exp,one_smul,add,h t]
  simp only [he]
  have hu := ((Real.hasDerivAt_cosh 0).sub_const 1).mul (d (plane i q))
  have hv := (Real.hasDerivAt_sinh 0).mul (d (K i q))
  simpa using! (d q).add (hu.add hv)

lemma slot1 (h : Regular μ p T) (hf : Good f) (v w z : Four) :
    Linear (fun u => W μ p T f u v w z) := by
  intro a b x y
  apply avg_linear (h x v w z f hf) (h y v w z f hf)
  intro t
  simp only [density,M,map_add,_root_.map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    inner_add_left,real_inner_smul_left]

lemma slot2 (h : Regular μ p T) (hf : Good f) (u w z : Four) :
    Linear (fun v => W μ p T f u v w z) := by
  intro a b x y
  apply avg_linear (h u x w z f hf) (h u y w z f hf)
  intro t
  simp only [density,M,map_add,_root_.map_smul,
    inner_add_left,real_inner_smul_left]

lemma slot3 (h : Regular μ p T) (hf : Good f) (u v z : Four) :
    Linear (fun w => W μ p T f u v w z) := by
  intro a b x y
  apply avg_linear (h u v x z f hf) (h u v y z f hf)
  intro t
  simp only [density,M,map_add,_root_.map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    inner_add_right,real_inner_smul_right]

lemma slot4 (h : Regular μ p T) (hf : Good f) (u v w : Four) :
    Linear (fun z => W μ p T f u v w z) := by
  intro a b x y
  apply avg_linear (h u v w x f hf) (h u v w y f hf)
  intro t
  simp only [density,M,map_add,_root_.map_smul,
    inner_add_right,real_inner_smul_right]

lemma change_fields (h : Regular μ p T) (hf : Good f) (i : J) (u v w z : Four) :
    HasDerivAt (fun a => W μ p T f (flow i a u) (flow i a v) (flow i a w) (flow i a z))
      (avg μ p f (act T (K i) u v w z)) 0 := by
  have hu (v w z : Four) :
      HasDerivAt (fun a => W μ p T f (flow i a u) v w z) (W μ p T f (K i u) v w z) 0 := by
    have he := step i u (G := fun _ u => W μ p T f u v w z) (G' := fun _ => 0)
      (fun _ => slot1 h hf v w z) (fun _ => hasDerivAt_const _ _)
    simpa using! he
  have hv (w z : Four) := step i v (G := fun a v => W μ p T f (flow i a u) v w z)
    (fun _ => slot2 h hf _ _ _) (fun v => hu v w z)
  have hw (z : Four) := step i w (G := fun a w => W μ p T f (flow i a u) (flow i a v) w z)
    (fun _ => slot3 h hf _ _ _) (fun w => hv w z)
  have hz := step i z (G := fun a z => W μ p T f (flow i a u) (flow i a v) (flow i a w) z)
    (fun _ => slot4 h hf _ _ _) hw
  simp only [flow_zero] at hz
  unfold act
  rw [four_add (h (K i u) v w z) (h u (K i v) w z)
    (h u v (K i w) z) (h u v w (K i z)) hf]
  exact hz

def LocallyFinite (μ : Measure Y) (p : Y → Four) (T : Y → Tensor) :=
  ∀ u v w z, BoundedMass μ p (density T u v w z)

lemma LocallyFinite.regular (h : LocallyFinite μ p T) (hp : Measurable p) : Regular μ p T :=
  fun u v w z => (h u v w z).test hp

theorem infinitesimal (hp : Measurable p) (h : LocallyFinite μ p T)
    (hc : Covariant μ p T) (i : J) : Inf μ p T (K i) := by
  have hr := h.regular hp
  intro u v w z
  refine ⟨regular_act hr _ _ _ _ _,fun f hf => ?_⟩
  have he : (fun a => W μ p T (f ∘ flow i a) u v w z) =
      (fun a => W μ p T f (flow i a u) (flow i a v) (flow i a w) (flow i a z)) :=
    funext fun a => hc i a f hf u v w z
  have hd := change_fields hr hf i u v w z
  rw [← he] at hd
  exact hd.unique (change_test hp (h u v w z) hf i)

lemma split_four (q : Four) : q = q.1 • e + ∑ i : J, coord i q • v i := by
  simp [e,v,coord,dir,dot,Fin.sum_univ_three]

lemma split_dot (p u : Four) : dot p.2 u.2 = ∑ i : J, coord i u * coord i p := by
  simp [coord,dir,dot,Fin.sum_univ_three]
  ring

lemma one_slot {q : Four} {t : Tensor} {w : Four} (hz : ∀ j : J, t (K j q) w = 0)
    (u : Four) : q.1 • t u w = mink q u • t e w := by
  have hv (j : J) : q.1 • t (v j) w = -(coord j q • t e w) := by
    have hh := hz j
    rw [K_vec,map_add,_root_.map_smul,_root_.map_smul,LinearMap.add_apply,
      LinearMap.smul_apply,LinearMap.smul_apply] at hh
    exact eq_neg_of_add_eq_zero_right hh
  conv_lhs => rw [split_four u]
  simp only [map_add,map_sum,_root_.map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    LinearMap.sum_apply,smul_add,Finset.smul_sum,mink,split_dot q u,sub_smul,
    Finset.sum_smul,mul_smul]
  rw [sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_comm q.1,hv,smul_neg]

/-- Real boost covariance, positive outer-product form and conservation
force longitudinality on the null spectrum, including its vertex.
Only local integrability of the tensor measure is required. -/
theorem longitudinal (hp : Measurable p) (h : LocallyFinite μ p T)
    (hc : Covariant μ p T) (hs : ∀ᵐ x ∂μ, p x ∈ cone)
    (hn : ∀ᵐ x ∂μ, mink (p x) (p x) = 0)
    (ht : ∀ᵐ x ∂μ, transverse (p x) (T x)) (u v : Four) :
    ∀ᵐ x ∂μ, ((p x).1^2) • T x u v =
      (mink (p x) u * mink (p x) v) • T x e e := by
  have hi (j : J) : Fixed μ p T j :=
    invariant hn (h.regular hp) (infinitesimal hp h hc) j
  have he (b : Four) : ∀ᵐ x ∂μ, ∀ j, T x (K j (p x)) b = 0 :=
    ae_all_iff.mpr fun j => (hi j).kill hs ht b
  filter_upwards [he v,he e,ht] with x h₁ h₂ hx
  rw [sq,mul_smul,one_slot h₁,hx.1 e v,smul_comm (p x).1,one_slot h₂,mul_smul]

end SpinGap.Pilot.Lie
