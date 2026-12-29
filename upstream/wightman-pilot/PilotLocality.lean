module

public import PilotWedge
public import TensorWightman.Tests

@[expose] public section

/-! Exchange of the two insertions. Locality enters solely on ordinary
real-time tests supported at spacelike relative coordinates. -/
open MeasureTheory Set Filter Topology Matrix Metric
open scoped Real Matrix
noncomputable section
namespace SpinGap.Pilot.Tensor
open Profile Pairing Tube

section Averaging
variable {U : Set H4} {x : H4} {f g : ℝ → H4 → ℂ}

export TensorWightman.QFT.Tensor (smoothBump bump_support test_integrable bump_error)

/-- Comparing the two boundary distributions on sufficiently small
compact tests recovers equality of the two continuous local values. -/
theorem recover (hU : IsOpen U) (hx : x ∈ U)
    (hf : ∀ y ∈ U, ∀ s : ℝ, ContinuousAt (Function.uncurry f) (s,y))
    (hg : ∀ y ∈ U, ∀ s : ℝ, ContinuousAt (Function.uncurry g) (s,y))
    (he : ∀ φ : SchwartzMap H4 ℂ, tsupport φ ⊆ U → ∃ c : ℂ,
      Tendsto (fun s => ∫ y, φ y * f s y) (𝓝[>] 0) (𝓝 c) ∧
      Tendsto (fun s => ∫ y, φ y * g s y) (𝓝[>] 0) (𝓝 c)) :
    f 0 x = g 0 x := by
  by_contra hne
  let ε := dist (f 0 x) (g 0 x) / 3
  have hε : 0 < ε := div_pos (dist_pos.mpr hne) (by norm_num)
  obtain ⟨I,hI,V,hV,h⟩ := mem_nhds_prod_iff.mp (inter_mem
    ((hf x hx 0).preimage_mem_nhds (ball_mem_nhds _ hε))
    ((hg x hx 0).preimage_mem_nhds (ball_mem_nhds _ hε)))
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (inter_mem (hU.mem_nhds hx) hV)
  let p : ContDiffBump x := ⟨r/4,r/2,by positivity,by linarith⟩
  have hp : tsupport (p.normed volume) ⊆ U ∩ V := by
    rw [p.tsupport_normed_eq]
    exact (closedBall_subset_ball (half_lt_self hr)).trans hr'
  have hu := hp.trans inter_subset_left
  obtain ⟨c,hf',hg'⟩ := he (smoothBump p) ((bump_support p).trans hu)
  have hi : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ I := eventually_nhdsWithin_of_eventually_nhds hI
  have h₁ : dist c (f 0 x) ≤ ε := by
    apply le_of_tendsto (hf'.dist tendsto_const_nhds)
    filter_upwards [hi] with s hs
    exact bump_error p hu hf (fun y hy => (h (show (s,y) ∈ I ×ˢ V from ⟨hs,(hp hy).2⟩)).1)
  have h₂ : dist c (g 0 x) ≤ ε := by
    apply le_of_tendsto (hg'.dist tendsto_const_nhds)
    filter_upwards [hi] with s hs
    exact bump_error p hu hg (fun y hy => (h (show (s,y) ∈ I ×ˢ V from ⟨hs,(hp hy).2⟩)).2)
  have ha := (dist_triangle_left (f 0 x) (g 0 x) c).trans (add_le_add h₁ h₂)
  dsimp only [ε] at *
  linarith

end Averaging
variable {W : PairDist 1} {d : Axis} {u : Space3} {x : ℝ}

/-- Boundary equality at every real point in a spacelike patch. -/
theorem local_point (h : RealData d W) (hl : Local W) {q : Four} (hq : inside d q) :
    sectionValue W d 0 q = (sectionValue W d 0 (-q))ᵀ := by
  have hv : coords q ∈ wedge d := by
    change inside d (coords.symm (coords q))
    rwa [ContinuousLinearEquiv.symm_apply_apply]
  apply Matrix.ext
  intro i j
  let f := fun s v => sectionValue W d s (event false v) i j
  let g := fun s v => sectionValue W d s (event true v) j i
  have he : f 0 (coords q) = g 0 (coords q) := by
    refine recover (open_wedge d) hv
      (fun _ hy s => section_cont W false hy s i j)
      (fun _ hy s => section_cont W true hy s j i) ?_
    intro φ hφ
    have he := congrArg (fun M : Block => M i j) (hl φ (fun _ hy => wedge_spacelike (hφ hy)))
    change W i j (transform false φ) = W j i (transform true φ) at he
    refine ⟨_,section_limit h false φ hφ i j,?_⟩
    rw [he,mul_comm (wickFactor i)]
    exact section_limit h true φ hφ j i
  simpa only [f,g,event,Bool.false_eq_true,ite_false,ite_true,
    ContinuousLinearEquiv.symm_apply_apply,transpose_apply] using! he

lemma reversed_section (h : RealData d W) (hl : Local W)
    (hu : dot d.e u = 0) {τ : ℝ} (hτ : |τ| < |x|) :
    chart W d u x (-(τ * Complex.I)) = (chart W d (-u) (-x) (τ * Complex.I))ᵀ := by
  let q : Four := (τ,u + x • d.e)
  have hx : longitudinal d q.2 = x := by
    simp only [q,longitudinal,dot_add',hu,dot_scale',d.unit,mul_one,zero_add]
  have hy : longitudinal d (-q).2 = -x := by
    change dot d.e (-q.2) = -x
    rw [dot_neg'',← hx]
    rfl
  have ht : transverse d q.2 = u := by
    rw [transverse,hx]; exact add_sub_cancel_right u _
  have ht' : transverse d (-q).2 = -u := by
    rw [transverse,hy]
    simp [q,neg_smul,sub_eq_add_neg,add_comm]
  have hi : inside d q := by rw [inside,hx]; exact hτ
  have e := local_point h hl hi
  rw [sectionValue,sectionValue,ht,ht',hx,hy] at e
  simpa only [realPoint,q,Prod.fst_neg,Complex.ofReal_neg,Complex.ofReal_zero,
    zero_sub,neg_mul,neg_neg] using! e

/-- Bosonic exchange throughout the strip follows from real locality
and analytic uniqueness. In particular it holds at equal time. -/
theorem chart_swap (h : RealData d W) (hl : Local W)
    (hu : dot d.e u = 0) {z : ℂ} (hz : z ∈ strip x) :
    chart W d u x z = (chart W d (-u) (-x) (-z))ᵀ := by
  have hx : 0 < |x| := (abs_nonneg z.im).trans_lt hz
  have h0 : (0:ℂ) ∈ strip x := by simpa only [strip,mem_ofPred_eq,Complex.zero_im,abs_zero]
  apply Matrix.ext
  intro i j
  let f := fun w => chart W d u x w i j
  let g := fun w => chart W d (-u) (-x) (-w) j i
  have ha : AnalyticOnNhd ℂ f (strip x) := chart_analytic W d u x i j
  have hb : AnalyticOnNhd ℂ g (strip x) := by
    intro w hw
    have hn : -w ∈ strip (-x) := by simpa only [strip,mem_ofPred_eq,Complex.neg_im,abs_neg] using! hw
    exact (chart_analytic W d (-u) (-x) j i _ hn).comp
      (show AnalyticAt ℂ (fun x : ℂ => -x) w from analyticAt_id.neg)
  have he : (0 : ℂ) ∈ closure ({w | f w = g w} \ {0}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨τ,hτ,hτ'⟩ := exists_between (lt_min hx hε)
    have hr := reversed_section h hl hu (show |τ| < |x| by
      rw [abs_of_pos hτ]; exact (lt_min_iff.mp hτ').1)
    refine ⟨-(τ * Complex.I),⟨?_,?_⟩,?_⟩
    · change chart W d u x _ i j = chart W d (-u) (-x) (- - (τ * Complex.I)) j i
      rw [hr,neg_neg,transpose_apply]
    · simp [hτ.ne',Complex.I_ne_zero]
    · rw [dist_zero_left,norm_neg,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos hτ]
      exact (lt_min_iff.mp hτ').2
  exact ha.eqOn_of_preconnected_of_mem_closure hb (strip_convex x).isPreconnected h0 he hz

end SpinGap.Pilot.Tensor
