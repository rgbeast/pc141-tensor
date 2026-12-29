module

public import PilotAtlas

@[expose] public section

/-! Exchange for arbitrary polarizations, derived from local commutativity
on tests in the reduced real-time variable. -/
open MeasureTheory Set Filter Topology Metric
open scoped Real
noncomputable section
namespace SpinGap.Pilot.Pair
open Profile Pairing
open Tube (RawTest positive Points)
open Tensor (longitudinal transverse gap gap_pos gap_rotation quarter_bound
  stripe stripe_real stripe_interior stripe_cont strip strip_convex positive_identity
  perp assemble long_cont perp_cont event event_inside event_cont inside wedge
  wedge_spacelike open_wedge realPoint realPoint_re realPoint_im Spacelike
  tubeForm tube_interior tube_realForm transform transform_apply clock_interior recover)

variable {ι : Type} {W : Kernel ι} {R : Rep ι}
    {d : Axis} {v : Space3} {t x : ℝ} {z : ℂ}

def slice (W : Kernel ι) (R : Rep ι) (d : Axis) (s : ℝ) (q : Four) (i j : ι) :=
  patch W R d q.2 (realPoint s q) i j

lemma patch_cont {X : Type} [TopologicalSpace X] {a : X}
    (W : Kernel ι) (R : Rep ι) (d : Axis) {v : X → Space3} {z : X → ℂ}
    (hv : Continuous v) (hz : Continuous z)
    (ha : |(z a).im| < |longitudinal d (v a)|) (i j : ι) :
    ContinuousAt (fun b => patch W R d (v b) (z b) i j) a := by
  have hx := (long_cont d).comp hv
  have hu := (perp_cont d).comp hv
  have hcont (θ : ℝ) {y : X → ℝ} {w : X → ℂ} (hy : Continuous y) (hw : Continuous w)
      (he : |(w a).im| < y a) :
      ContinuousAt (fun b => rotated W R d θ (transverse d (v b)) (y b) (w b) i j) a := by
    have hm := stripe_interior d (transverse d (v a)) he
    have ht := (Residual.packet_cont hm).comp
      (f := fun b => stripe d (transverse d (v b)) (y b) (w b)) (stripe_cont d hu hy hw).continuousAt
    exact (W _ _).continuous.continuousAt.comp ht
  rcases lt_or_gt_of_ne (abs_pos.mp ((abs_nonneg _).trans_lt ha)) with h|h
  · rw [abs_of_neg h] at ha
    apply (hcont (-(π/2)) hx.neg hz ha).congr
    filter_upwards [hx.continuousAt.eventually (gt_mem_nhds h)] with b hb
    change longitudinal d (v b) < 0 at hb
    simp only [patch,ite_eq_right (not_lt_of_ge (le_of_lt hb)),Pi.neg_apply,Function.comp_apply]
  · rw [abs_of_pos h] at ha
    have he : |(-(z a)).im| < longitudinal d (v a) := by simpa using! ha
    apply (hcont (π/2) hx hz.neg he).congr
    filter_upwards [hx.continuousAt.eventually (lt_mem_nhds h)] with b hb
    change 0 < longitudinal d (v b) at hb
    simp only [patch,ite_eq_left hb,Pi.neg_apply,Function.comp_apply]

lemma slice_cont (W : Kernel ι) (R : Rep ι) (rev : Bool)
    {p : H4} (hp : p ∈ wedge d) (s : ℝ) (i j : ι) :
    ContinuousAt (fun a : ℝ × H4 => slice W R d a.1 (event rev a.2) i j) (s,p) := by
  have hq : Continuous (fun a : ℝ × H4 => event rev a.2) := (event_cont rev).comp continuous_snd
  have hc : Continuous (fun a : ℝ × H4 => realPoint a.1 (event rev a.2)) :=
    (Complex.continuous_ofReal.comp continuous_fst).sub
      ((Complex.continuous_ofReal.comp hq.fst).mul continuous_const)
  apply patch_cont W R d hq.snd hc
  rw [realPoint_im,abs_neg]
  exact event_inside hp rev

lemma slice_limit (h : Data W R) (rev : Bool) (φ : SchwartzMap H4 ℂ)
    (hp : tsupport φ ⊆ wedge d) (i j : ι) :
    Tendsto (fun s : ℝ => ∫ v, φ v * slice W R d s (event rev v) i j)
      (𝓝[>] 0) (𝓝 (W i j (transform rev φ))) := by
  have hc : Carriers.OnCompact (Cone.cone 1) (W i j) :=
    fun f hf hz => h.support i j f hf (fun p hp => hz p (causal_sub 1 hp))
  have ht := Boundary.weak_limit volume φ clock_interior (Residual.waves_re (Tensor.frequency rev))
    (transform_apply rev φ) (W i j) hc (Cone.cone_closed 1)
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  apply integral_congr_ae
  filter_upwards with v
  by_cases hv : φ v = 0
  · simp [hv]
  have hi := event_inside (hp (subset_tsupport _ hv)) rev
  have hz : realPoint s (event rev v) ∈ strip (longitudinal d (event rev v).2) := by
    change |(realPoint s (event rev v)).im| < _
    rw [realPoint_im,abs_neg]
    exact hi
  have hr : 0 < (realPoint s (event rev v)).re := by rw [realPoint_re]; exact hs
  rw [slice,patch_tube h hr hz,north,tube_realForm]

theorem spacelike (h : Data W R) {q : Four} (hq : inside d q) (i j : ι) :
    slice W R d 0 q i j = slice W R d 0 (-q) j i := by
  have hv : coords q ∈ wedge d := by
    change inside d (coords.symm (coords q))
    rwa [ContinuousLinearEquiv.symm_apply_apply]
  let f := fun s v => slice W R d s (event false v) i j
  let g := fun s v => slice W R d s (event true v) j i
  have he : f 0 (coords q) = g 0 (coords q) := by
    refine recover (open_wedge d) hv
      (fun _ hy s => slice_cont W R false hy s i j)
      (fun _ hy s => slice_cont W R true hy s j i) ?_
    intro φ hφ
    refine ⟨_,slice_limit h false φ hφ i j,?_⟩
    rw [h.local_comm i j φ (fun _ hy => wedge_spacelike (hφ hy))]
    exact slice_limit h true φ hφ j i
  simpa only [f,g,event,Bool.false_eq_true,ite_false,ite_true,
    ContinuousLinearEquiv.symm_apply_apply] using! he
lemma longitudinal_neg (d : Axis) (v : Space3) :
    longitudinal d (-v) = -longitudinal d v := dot_neg'' _ _

/-- Permutation symmetry is derived throughout the strip, without any
assumption on the relative signs of the individual spectral amplitudes. -/
theorem exchange (h : Data W R) (hz : z ∈ strip (longitudinal d v)) (i j : ι) :
    patch W R d v z i j = patch W R d (-v) (-z) j i := by
  let x := longitudinal d v
  have hx : 0 < |x| := (abs_nonneg z.im).trans_lt hz
  have h0 : (0:ℂ) ∈ strip x := by simpa only [strip,mem_ofPred_eq,Complex.zero_im,abs_zero]
  let f := fun w => patch W R d v w i j
  let g := fun w => patch W R d (-v) (-w) j i
  have ha : AnalyticOnNhd ℂ f (strip x) := patch_analytic W R d v i j
  have hb : AnalyticOnNhd ℂ g (strip x) := by
    intro w hw
    have hn : -w ∈ strip (longitudinal d (-v)) := by
      simpa only [longitudinal_neg,strip,mem_ofPred_eq,Complex.neg_im,abs_neg] using! hw
    exact (patch_analytic W R d (-v) j i _ hn).comp
      (show AnalyticAt ℂ (fun x : ℂ => -x) w from analyticAt_id.neg)
  have he : (0 : ℂ) ∈ closure ({w | f w = g w} \ {0}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨τ,hτ,hτ'⟩ := exists_between (lt_min hx hε)
    have ht : inside d (τ,v) := by
      change |τ| < |x|
      rw [abs_of_pos hτ]; exact (lt_min_iff.mp hτ').1
    have hr := spacelike h ht i j
    refine ⟨-(τ * Complex.I),⟨?_,?_⟩,?_⟩
    · simpa only [f,g,mem_ofPred_eq,slice,realPoint,Prod.fst_neg,Prod.snd_neg,Complex.ofReal_zero,
        zero_sub,Complex.ofReal_neg,neg_mul,neg_neg] using! hr
    · simp [hτ.ne',Complex.I_ne_zero]
    · rw [dist_zero_left,norm_neg,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos hτ]
      exact (lt_min_iff.mp hτ').2
  exact ha.eqOn_of_preconnected_of_mem_closure hb (strip_convex x).isPreconnected h0 he hz

end SpinGap.Pilot.Pair
