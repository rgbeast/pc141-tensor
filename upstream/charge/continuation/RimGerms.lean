module

public import ChargeEndpoint

@[expose] public section

open scoped ContDiff

/-! From comparison only on the imaginary axis to common continuous
germs at the spatial rim. This follow-up is independent of the
particular tilted chart chosen near each spatial point. -/
open MeasureTheory Set Filter Topology Function Metric
open scoped Real
noncomputable section
namespace SpinGap.Pilot.ChargeBoundary
open Profile Tube

/-- Starting at the nonzero imaginary time with the same imaginary
part as z, continue along a horizontal segment in the open half-disk. -/
lemma across {g h : ℂ → ℂ} {r : ℝ} {z : ℂ} (hz : ‖z‖ < r/3) (hn : z.im ≠ 0)
    (hol : ∀ w ∈ ball (0:ℂ) r, w.im ≠ 0 → AnalyticAt ℂ g w ∧ AnalyticAt ℂ h w)
    (agree : ∀ t : ℝ, axisTime t ∈ ball (0:ℂ) r → t ≠ 0 → g (axisTime t) = h (axisTime t)) :
    g z = h z := by
  let a := axisTime z.im
  let p (w : ℂ) := w + a
  have hr : 0 < r / 3 := (norm_nonneg _).trans_lt hz
  have ha : ‖a‖ < r/3 := by
    simp only [a,axisTime,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact (Complex.abs_im_le_norm z).trans_lt hz
  let U := Complex.ofReal '' Ioo (-(r/3)) (r/3)
  have hc : IsPreconnected U := isPreconnected_Ioo.image _ Complex.continuous_ofReal.continuousOn
  have h0 : (0:ℂ) ∈ U := ⟨0,abs_lt.mp (by simpa using! hr),Complex.ofReal_zero⟩
  have he : (z.re : ℂ) ∈ U :=
    ⟨z.re,abs_lt.mp ((Complex.abs_re_le_norm z).trans_lt hz),rfl⟩
  have hp (w : ℂ) (hw : w ∈ U) :
      AnalyticAt ℂ (g ∘ p) w ∧ AnalyticAt ℂ (h ∘ p) w := by
    obtain ⟨t,ht,rfl⟩ := hw
    have ht' := abs_lt.mpr ht
    have hd : p (↑t) ∈ ball (0:ℂ) r := by
      rw [mem_ball,dist_zero_right]
      apply lt_of_le_of_lt (norm_add_le (↑t : ℂ) a)
      rw [Complex.norm_real,Real.norm_eq_abs]
      linarith
    have hn' : (p (↑t)).im ≠ 0 := by simpa [p,a,axis_im] using! hn
    have hb : AnalyticAt ℂ p (↑t : ℂ) := analyticAt_id.add analyticAt_const
    exact ⟨(hol _ hd hn').1.comp hb,(hol _ hd hn').2.comp hb⟩
  have hh : ∀ᶠ t : ℝ in 𝓝 0, (g ∘ p) (↑t * Complex.I) = (h ∘ p) (↑t * Complex.I) := by
    have h₀ : a ∈ ball (0:ℂ) r := by rw [mem_ball,dist_zero_right]; linarith
    have hu : Tendsto (fun t => t + z.im) (𝓝 (0:ℝ)) (𝓝 z.im) := by
      simpa only [id_eq,zero_add] using! (continuous_id.fun_add (continuous_const (y := z.im))).tendsto (0:ℝ)
    filter_upwards [hu.eventually (eventually_ne_nhds hn),
      (axis_cont.continuousAt.tendsto.comp hu).eventually (isOpen_ball.mem_nhds h₀)] with t ht hv
    have heq : p (↑t * Complex.I) = axisTime (t + z.im) := by
      simp [p,a,axisTime,add_mul]
    rw [comp_apply,comp_apply,heq,agree _ hv ht]
  have hg : AnalyticOnNhd ℂ (g ∘ p) U := fun w hw => (hp w hw).1
  have hh' : AnalyticOnNhd ℂ (h ∘ p) U := fun w hw => (hp w hw).2
  have eq := hg.eqOn_of_preconnected_of_mem_closure hh' hc h0
    (Multi.direction_accumulation Complex.I_ne_zero hh) he
  simpa only [comp_apply,p,a,axisTime,Complex.re_add_im] using! eq

def fill (G : ℂ → Space3 → ℂ) (z : ℂ) (x : Space3) :=
  limUnder (𝓝[>] (0:ℝ)) fun s => G (z + axisTime s) x

lemma fill_local {G H : ℂ → Space3 → ℂ} {p : ℂ × Space3}
    (hc : ContinuousAt (uncurry H) p)
    (he : ∀ᶠ q in 𝓝 p, q.1.im ≠ 0 → G q.1 q.2 = H q.1 q.2) :
    fill G p.1 p.2 = H p.1 p.2 := by
  have ht : Tendsto (fun s : ℝ => (p.1 + axisTime s,p.2)) (𝓝[>] 0) (𝓝 p) := by
    have h : Continuous (fun s : ℝ => (p.1 + axisTime s,p.2)) :=
      (continuous_const.add axis_cont).prodMk continuous_const
    simpa [axisTime] using! (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hn : ∀ᶠ s : ℝ in 𝓝[>] 0, (p.1 + axisTime s).im ≠ 0 := by
    by_cases h : p.1.im = 0
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simpa only [Complex.add_im,h,axis_im,zero_add] using! ne_of_gt (show 0 < s from hs)
    exact ((Complex.continuous_im.comp continuous_fst).continuousAt.tendsto.comp ht).eventually
      (eventually_ne_nhds h)
  unfold fill
  apply Tendsto.limUnder_eq
  apply (hc.tendsto.comp ht).congr'
  filter_upwards [ht.eventually he,hn] with s he' hn'
  exact (he' hn').symm

theorem common_of_axis {G : ℂ → Space3 → ℂ} {f : Space3 → ℝ}
    (h : ∀ x ∈ tsupport f, ∃ H : ℂ → Space3 → ℂ, ∀ᶠ p in 𝓝 ((0:ℂ),x),
      ContinuousAt (uncurry H) p ∧ (p.1.im ≠ 0 →
        AnalyticAt ℂ (fun z => G z p.2) p.1 ∧ AnalyticAt ℂ (fun z => H z p.2) p.1 ∧
        (p.1.re = 0 → G p.1 p.2 = H p.1 p.2))) :
    Common f G (fill G) := by
  intro x hx
  obtain ⟨H,hh⟩ := h x hx
  obtain ⟨U,hU,V,hV,hsub⟩ := mem_nhds_prod_iff.mp hh
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hU
  have he : ∀ᶠ p in 𝓝 ((0:ℂ),x), p.1.im ≠ 0 → G p.1 p.2 = H p.1 p.2 := by
    filter_upwards [prod_mem_nhds (ball_mem_nhds (0:ℂ) (by positivity : 0 < r/3)) hV]
      with p hp
    intro hne
    have hk (w : ℂ) (hw : w ∈ ball (0:ℂ) r) :=
      (hsub (show (w,p.2) ∈ U ×ˢ V from ⟨hr' hw,hp.2⟩)).2
    apply across (g := fun z => G z p.2) (h := fun z => H z p.2)
      (r := r) (by simpa only [mem_ball,dist_zero_right] using! hp.1) hne
    · exact fun w hw hn => ⟨(hk w hw hn).1,(hk w hw hn).2.1⟩
    · intro t ht hn
      exact (hk _ ht (by rwa [axis_im])).2.2 (by simp [axisTime])
  have hf : uncurry (fill G) =ᶠ[𝓝 ((0:ℂ),x)] uncurry H := by
    filter_upwards [hh,he.eventually_nhds] with p hp hu
    exact fill_local hp.1 hu
  filter_upwards [hh,he,hf,hf.eventually_nhds] with p hp ha hb hc
  exact ⟨hp.1.congr (Filter.EventuallyEq.symm hc),fun hn => (ha hn).trans hb.symm⟩

end SpinGap.Pilot.ChargeBoundary

namespace SpinGap.Pilot.ChargeBoundary
open Profile Tube Wightman
variable {n m : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {d : Last.Data E} {F : System d L}
    {i : Fin n} {y : Points n} {before : Bool} {z : ℂ} {r : ℝ}

lemma GoodWidth.density_hol (h : GoodWidth i y r) (hz : depth before z ∈ Ioo (0:ℝ) r)
    (W : Dist (n+1)) (x : Space3) :
    AnalyticAt ℂ (fun w => densityAt W i before y w x) z := by
  have hu : z ∈ Residual.domain (Cone.cone (n+1)) (base i before (Cone.exponent n y) x)
      (slope i before) := by
    rw [Residual.domain,mem_preimage,← full_line]
    exact extract_interior _ (h before _ hz _)
  simp only [densityAt,atSpace,full_line]
  exact Residual.line_analytic W _ hu

lemma GoodWidth.rim_hol (h : GoodWidth i y r) (hn : z.im ≠ 0) (hr : |z.im| < r)
    (A : StressTensor F) (a : Fin n → L) (k : Fin 3) (x : Space3) :
    AnalyticAt ℂ (fun w => rimValue A a i y k w x) z := by
  rcases lt_or_gt_of_ne hn with hs|hs
  · have he : depth true z ∈ Ioo (0:ℝ) r :=
      ⟨neg_pos.mpr hs,by rw [abs_of_neg hs] at hr; exact hr⟩
    apply (h.density_hol he (inserted A a i true k.succ) x).congr
    filter_upwards [Complex.continuous_im.continuousAt.eventually (gt_mem_nhds hs)] with w hw
    simp only [rimValue,decide_eq_true hw]
  · have he : depth false z ∈ Ioo (0:ℝ) r :=
      ⟨hs,by rw [abs_of_pos hs] at hr; exact hr⟩
    apply (h.density_hol he (inserted A a i false k.succ) x).congr
    filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hs)] with w hw
    simp only [rimValue,decide_eq_false (not_lt.mpr (le_of_lt hw))]

open Multi
open Fields (Args)
variable {Tag : Type} {rank : Tag → ℕ}

def turned (W : Dist m) (Y : Space3 → Points m) (v : Points m) (z : ℂ) (x : Space3) :=
  ray W (Y x) v (z * -Complex.I)

lemma local_turn (W : Dist m) (Y : Space3 → Points m) (v : Points m)
    (hc : Continuous Y) {x : Space3} (hx : Y x ∈ positive m) :
    ∀ᶠ p in 𝓝 ((0:ℂ),x), ContinuousAt (uncurry (turned W Y v)) p ∧
      AnalyticAt ℂ (fun z => turned W Y v z p.2) p.1 := by
  let ℓ (p : ℂ × Space3) := path (Y p.2) v (p.1 * -Complex.I)
  have hc' : Continuous ℓ :=
    ((Cone.exponent m).continuous.comp (hc.comp continuous_snd)).add
      ((continuous_fst.mul continuous_const).smul continuous_const)
  have hh : ℓ (0,x) ∈ Residual.interior (Cone.cone m) := by
    simp only [ℓ,zero_mul,path_zero]
    exact Cone.damping hx
  filter_upwards [(hc'.continuousAt (x := (0,x))).eventually
    ((Residual.interior_open _).mem_nhds hh)] with p hp
  constructor
  · exact W.continuous.continuousAt.comp (f := fun q => Residual.packet (Cone.cone m) (ℓ q))
      ((Residual.packet_cont hp).comp (f := ℓ) hc'.continuousAt)
  · have he : AnalyticAt ℂ (ray W (Y p.2) v) (p.1 * -Complex.I) :=
      Residual.line_analytic W _ hp
    exact he.comp (f := fun z => z * -Complex.I) (analyticAt_id.mul analyticAt_const)

lemma axis_turn (W : Dist m) (Y : Space3 → Points m) (v : Points m) (t : ℝ) (x : Space3) :
    turned W Y v (axisTime t) x = value W (Y x + t • v) := by
  rw [turned,axisTime,mul_assoc,mul_neg,Complex.I_mul_I,neg_neg,mul_one,ray_real]

/-- Extend a one-time motion of a separated Schwinger configuration.
The chart may depend on the spatial base point. -/
theorem schwinger_extension (M : Multiplet F rank) (hw : F.Fixed) (u : Fin m → Args rank)
    (X : Space3 → Points m) (v : Points m) (hx : Continuous X) {x : Space3}
    (hi : Injective (X x)) :
    ∃ H : ℂ → Space3 → ℂ, ∀ᶠ p in 𝓝 ((0:ℂ),x),
      ContinuousAt (uncurry H) p ∧ AnalyticAt ℂ (fun w => H w p.2) p.1 ∧
      H (axisTime p.1.im) p.2 = M.schwinger u (X p.2 + p.1.im • v) := by
  obtain ⟨⟨A,σ⟩,hσ⟩ := TensorWightman.QFT.Wightman.Multiplet.atlas_exists hi
  change A.chamber (X x ∘ σ) at hσ
  let Y := fun y => A.sheet (X y ∘ σ)
  let w := A.tangent m (v ∘ σ)
  let W := M.amplitude (A.orient (u ∘ σ))
  have hc : Continuous Y := (A.sheet_cont m).comp ((permute σ).continuous.comp hx)
  have hp : Y x ∈ positive m := A.sheet_pos.mpr hσ
  let B (p : ℂ × Space3) := (X p.2 + p.1.im • v) ∘ σ
  have hb : Continuous B := (permute σ).continuous.comp ((hx.comp continuous_snd).add
    ((Complex.continuous_im.comp continuous_fst).smul continuous_const))
  have h₀ : A.chamber (B (0,x)) := by simpa [B] using! hσ
  refine ⟨turned W Y w,?_⟩
  filter_upwards [local_turn W Y w hc hp, (hb.continuousAt (x := (0,x))).eventually
    ((A.open_chamber m).mem_nhds h₀)] with p ht hA
  refine ⟨ht.1,ht.2,?_⟩
  rw [axis_turn,M.schwinger_chart hw u σ (A := A) (x := X p.2 + p.1.im • v) hA]
  change value W (A.sheet (X p.2 ∘ σ) + p.1.im • A.tangent m (v ∘ σ)) =
    value W (A.sheet ((X p.2 ∘ σ) + p.1.im • (v ∘ σ)))
  rw [A.sheet_add]

/-- To obtain Common for the actual stress rim it suffices to compare
its two imaginary-time readings with the Euclidean function locally.
No hypothesis in this statement concerns complex-time continuation. -/
theorem rim_of_euclidean (M : Multiplet F rank) (hw : F.Fixed) (u : Fin m → Args rank)
    (X : Space3 → Points m) (v : Points m) (hx : Continuous X)
    (A : StressTensor F) (a : Fin n → L) (i : Fin n) (hy : y ∈ positive n)
    (k : Fin 3) {b : Space3 → ℝ}
    (hi : ∀ x ∈ tsupport (gradient b k), Injective (X x))
    (he : ∀ x ∈ tsupport (gradient b k), ∀ᶠ p in 𝓝 ((0:ℝ),x), p.1 ≠ 0 →
      rimValue A a i y k (axisTime p.1) p.2 = M.schwinger u (X p.2 + p.1 • v)) :
    Common (gradient b k) (rimValue A a i y k) (fill (rimValue A a i y k)) := by
  obtain ⟨δ,hδ,hd⟩ := width i hy
  apply common_of_axis
  intro x hxx
  obtain ⟨H,hH⟩ := schwinger_extension M hw u X v hx (hi x hxx)
  have ht : Tendsto (fun p : ℂ × Space3 => (p.1.im,p.2)) (𝓝 ((0:ℂ),x)) (𝓝 ((0:ℝ),x)) :=
    ((Complex.continuous_im.comp continuous_fst).prodMk continuous_snd).tendsto _
  have hr : ∀ᶠ p in 𝓝 ((0:ℂ),x), |p.1.im| < δ :=
    (Complex.continuous_im.comp continuous_fst).abs.continuousAt.eventually
      (gt_mem_nhds (by simpa using! hδ : |(((0:ℂ),x).1).im| < δ))
  refine ⟨H,?_⟩
  filter_upwards [hH,ht.eventually (he x hxx),hr] with p hh he' hr'
  refine ⟨hh.1,fun hn => ⟨hd.rim_hol hn hr' A a k p.2,hh.2.1,?_⟩⟩
  intro hz
  have eq := (he' hn).trans hh.2.2.symm
  have hp : axisTime p.1.im = p.1 := by
    have e := Complex.re_add_im p.1
    simpa only [hz,Complex.ofReal_zero,zero_add,axisTime] using! e
  change rimValue A a i y k (axisTime p.1.im) p.2 = H (axisTime p.1.im) p.2 at eq
  rw [hp] at eq
  exact eq

end SpinGap.Pilot.ChargeBoundary

namespace SpinGap.Pilot.Wightman.FieldsOn
open Profile Tube ChargeBoundary
open Fields (Args)
variable {n m : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {d : Last.Data E}
    {F : FieldsOn d L} {A : F.CompactStress} {Tag Other : Type} {r : Tag → ℕ}
    {rank : Other → ℕ} {a : Fin n → L} {i : Fin n} {y : Points n} {b : Space3 → ℝ}
    {hb : ContDiff ℝ ∞ b} {hk : HasCompactSupport b} {R : ℝ}

/-- The one-event formula from the original commutator and a comparison
of ordered Euclidean readings for real, nonzero inserted times. -/
theorem charge_from_euclidean (C : F.Components r) (hR : 0 < R)
    (h : A.LocalTime (a i) b hb hk R) (hy : y ∈ positive n)
    (M : Multiplet F.system rank) (u : Fin 3 → Fin m → Args rank)
    (X : Space3 → Points m) (v : Points m) (hx : Continuous X)
    (hi : ∀ k, ∀ x ∈ tsupport (gradient b k), Injective (X x))
    (he : ∀ k, ∀ x ∈ tsupport (gradient b k), ∀ᶠ p in 𝓝 ((0:ℝ),x), p.1 ≠ 0 →
      rimValue A.tensor a i y k (axisTime p.1) p.2 = M.schwinger (u k) (X p.2 + p.1 • v)) :
    Tendsto (fun s => Charge.jump (fieldCharge A.tensor a i y b) s 0)
      (𝓝[>] 0) (𝓝 (ChargeBoundary.response F.system a i y)) ∧
    ∃ ρ ∈ Ioc (0:ℝ) R, ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → (θ =ᶠ[𝓝 0] fun _ => 1) →
      tsupport θ ⊆ Ioo (-ρ) ρ →
      (∫ t in (-ρ)..ρ, verticalFlux (fieldCharge A.tensor a i y b)
        (ChargeBoundary.extend (rim A.tensor a i y b)
          (rimAtZero b (fun k => fill (rimValue A.tensor a i y k)))) θ t) =
        ChargeBoundary.response F.system a i y := by
  apply charge_integral (A := A) (a := a) (i := i)
    (H := fun k => fill (rimValue A.tensor a i y k)) C hR h hy
  intro k
  exact rim_of_euclidean M (C.family.generators C.span).fixed (u k) X v hx
    A.tensor a i hy k (hi k) (he k)

end SpinGap.Pilot.Wightman.FieldsOn
