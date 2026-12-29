module

public import ChargeShear
public import PilotFamily
public import PilotDirectional

@[expose] public section

/-! The local charge calculation in the momentum convention of the
ordered Wightman functions. The physical spatial momentum is the negative
of the spatial Fourier coefficient. The insertion is immediately before
or after event i. In both cases the new short gap has index i.succ. -/
open MeasureTheory Set Filter Topology Function
open scoped Real
noncomputable section
namespace SpinGap.Pilot.ChargeBoundary
open Residual Profile Tube Tensor
variable {n : ℕ}

def extract (k : Fin (n+1)) : Points (n+1) ≃L[ℝ] (Points n × P1) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun p => (p ∘ k.succAbove,fun _ => p k)
    invFun := fun z => Fin.insertNth (α := fun _ => Four) k (z.2 0) z.1
    left_inv := by
      intro p
      exact Fin.insertNth_eq_iff.mpr ⟨rfl,rfl⟩
    right_inv := by
      rintro ⟨p,q⟩
      apply Prod.ext
      · exact Fin.insertNth_comp_succAbove k _ _
      · funext j
        fin_cases j
        exact Fin.insertNth_apply_same (α := fun _ => Four) k (q 0) p
    map_add' := by intro p q; rfl
    map_smul' := by intro a p; rfl }

def carrier (n : ℕ) := Cone.cone n ×ˢ Cone.cone 1

lemma extract_cone (k : Fin (n+1)) {p : Points (n+1)} (hp : p ∈ Cone.cone (n+1)) :
    extract k p ∈ carrier n := ⟨fun j => hp (k.succAbove j),fun _ => hp k⟩

lemma extract_lower (k : Fin (n+1)) (p : Points (n+1)) : ‖p‖ ≤ ‖extract k p‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  rw [Fin.forall_iff_succAbove k]
  constructor
  · exact (norm_le_pi_norm (extract k p).2 0).trans (norm_snd_le _)
  · exact fun j => (norm_le_pi_norm (extract k p).1 j).trans (norm_fst_le _)

def isolate (k : Fin (n+1)) (W : Dist (n+1)) :=
  W.comp (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (extract k))

lemma isolate_on (k : Fin (n+1)) {W : Dist (n+1)} (hw : Carriers.OnCompact (causal (n+1)) W) :
    Carriers.OnCompact (carrier n) (isolate k W) := by
  intro f hf hz
  apply hw (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (extract k) f)
    (hf.comp_homeomorph (extract k).toHomeomorph)
  intro p hp
  exact (hz _ (extract_cone k (causal_sub _ hp))).comp_tendsto ((extract k).continuous.tendsto p)

lemma extract_interior (k : Fin (n+1)) {A : Form (Points n × P1)}
    (ha : A ∈ Residual.interior (carrier n)) :
    A.comp (extract k).toContinuousLinearMap ∈ Residual.interior (Cone.cone (n+1)) := by
  obtain ⟨c,hc,h⟩ := ha
  exact ⟨c,hc,fun p hp => (h _ (extract_cone k hp)).trans
    (neg_le_neg (mul_le_mul_of_nonneg_left (extract_lower k p) hc.le))⟩

lemma isolate_packet (k : Fin (n+1)) {W : Dist (n+1)} (hw : Carriers.OnCompact (causal (n+1)) W)
    {A : Form (Points n × P1)} (ha : A ∈ Residual.interior (carrier n)) :
    isolate k W (packet (carrier n) A) =
      W (packet (Cone.cone (n+1)) (A.comp (extract k).toContinuousLinearMap)) := by
  apply germ_eq hw (causal_closed _)
  intro p hp
  have h := causal_sub _ hp
  exact ((packet_near ha (extract_cone k h)).comp_tendsto
    ((extract k).continuous.tendsto p)).trans (packet_near (extract_interior k ha) h).symm

/-- The entry immediately to the right of the selected event may be absent. -/
def next (i : Fin n) : Option (Fin n) :=
  if h : i.val+1 < n then some ⟨i.val+1,h⟩ else none

def pick : Option (Fin n) → Points n →L[ℝ] P1
  | none => 0
  | some j => ContinuousLinearMap.pi fun _ =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Four) j

def neighbor (i : Fin n) (before : Bool) :=
  pick (if before then some i else next i)

def offset (i : Fin n) (before : Bool) :=
  if before then neighbor i before else -neighbor i before

def sign (before : Bool) : P1 ≃L[ℝ] P1 :=
  if before then (LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv
  else ContinuousLinearEquiv.refl ℝ _

lemma before_momentum (i : Fin n) (z : Points n × P1) :
    transfer (offset i true) (sign true) z = neighbor i true z.1 - z.2 := by
  rw [transfer_apply,sub_eq_add_neg,add_comm]
  rfl

lemma after_momentum (i : Fin n) (z : Points n × P1) :
    transfer (offset i false) (sign false) z = z.2 - neighbor i false z.1 := by
  rw [transfer_apply,sub_eq_add_neg]
  rfl

def outer (i : Fin n) (before : Bool) (A : Form (Points n)) (s : ℝ) :=
  A - s • clock.comp (neighbor i before)

def short (i : Fin n) (before : Bool) (A : Form (Points n)) (s : ℝ) (v : H4) :=
  (outer i before A s).coprod (s • clock) +
    wave (offset i before) (sign before) (waves (frequency false)) v

def full (i : Fin n) (before : Bool) (A : Form (Points n)) (s : ℝ) (v : H4) :=
  (short i before A s v).comp (extract i.succ).toContinuousLinearMap

lemma outer_limit (i : Fin n) (before : Bool) (A : Form (Points n)) :
    Tendsto (outer i before A) (𝓝[>] 0) (𝓝 A) := by
  have ht : Continuous (outer i before A) := continuous_const.sub
    (continuous_id.smul continuous_const)
  have he : outer i before A 0 = A := by
    ext1 p
    simp [outer]
  have h := ht.tendsto 0
  rw [he] at h
  exact h.mono_left nhdsWithin_le_nhds

lemma short_interior (i : Fin n) (before : Bool) {A : Form (Points n)}
    (ha : A ∈ Residual.interior (Cone.cone n)) :
    ∀ᶠ s in 𝓝[>] 0, ∀ v, short i before A s v ∈ Residual.interior (carrier n) := by
  filter_upwards [(outer_limit i before A).eventually
    ((interior_open _).mem_nhds ha),self_mem_nhdsWithin] with s hs h0
  intro v
  exact translate_mem (product_interior hs (Boundary.scale_interior clock_interior h0))
    (K := wave (offset i before) (sign before) (waves (frequency false)))
    (fun w p => waves_re (frequency false) w (transfer (offset i before) (sign before) p)) v

/-- The external heat factor can grow in the neighboring energy. The
inserted heat factor has the opposite sign in the new momentum. -/
lemma thermal (i : Fin n) (before : Bool) (A : Form (Points n))
    (s : ℝ) (z : Points n × P1) :
    (outer i before A s).coprod (s • clock) z =
      A z.1 + (s : ℂ) * ((↑(neighbor i before z.1 0).1 : ℂ) - ↑(z.2 0).1) := by
  simp only [ContinuousLinearMap.coprod_apply,outer,sub_apply,
    ContinuousLinearMap.comp_apply,smul_apply,Complex.real_smul,clock_apply]
  ring

def limitTest (i : Fin n) (before : Bool) (φ : Corr.SpaceTest) (f : RawTest n) :
    RawTest (n+1) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (extract i.succ)
    (test (offset i before) (sign before) f (transform false φ))

def reading (W : Dist (n+1)) (i : Fin n) (before : Bool)
    (A : Form (Points n)) (s : ℝ) (v : H4) :=
  W (packet (Cone.cone (n+1)) (full i before A s v))

/-- An arbitrary fixed field list, arbitrary position of the stress
insertion and either real-time boundary value. -/
theorem reading_limit (i : Fin n) (before : Bool) (φ : Corr.SpaceTest)
    {A : Form (Points n)} (ha : A ∈ Residual.interior (Cone.cone n))
    {W : Dist (n+1)} (hw : Carriers.OnCompact (causal (n+1)) W) :
    Tendsto (fun s => ∫ v, φ v * reading W i before A s v) (𝓝[>] 0)
      (𝓝 (W (limitTest i before φ (packet (Cone.cone n) A)))) := by
  have ht := split_limit volume φ (offset i before) (sign before)
    (outer_limit i before A) ha clock_interior (waves_re (frequency false))
    (transform_apply false φ) (isolate i.succ W) (isolate_on _ hw)
    ((Cone.cone_closed n).prod (Cone.cone_closed 1))
  apply ht.congr'
  filter_upwards [short_interior i before ha] with s hs
  apply integral_congr_ae
  filter_upwards with v
  exact congrArg (φ v * ·) (isolate_packet i.succ hw (hs v))

end SpinGap.Pilot.ChargeBoundary
