module

public import WardCompact

@[expose] public section

open scoped ContDiff

/-! A product cutoff in relative coordinates. Differentiation in the
four absolute coordinates produces the time and rim weights. -/
open MeasureTheory Set Filter Topology Function
open scoped Real InnerProductSpace
noncomputable section
namespace SpinGap.Pilot.ChargeBoundary
open Profile Tube
variable {n : ℕ}
open Multi
variable {θ : ℝ → ℝ} {b : Space3 → ℝ}

def cylinder (p : Four) (θ : ℝ → ℝ) (b : Space3 → ℝ) (z : Four) :=
  θ (z.1-p.1) * b (z.2-p.2)

lemma cylinder_smooth (p : Four) (hθ : ContDiff ℝ ∞ θ) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (cylinder p θ b) :=
  (hθ.comp (contDiff_fst.sub contDiff_const)).mul (hb.comp (contDiff_snd.sub contDiff_const))

lemma cylinder_compact (p : Four) (hθ : HasCompactSupport θ) (hb : HasCompactSupport b) :
    HasCompactSupport (cylinder p θ b) := by
  have ht : IsCompact (tsupport θ ×ˢ tsupport b) := IsCompact.prod hθ hb
  apply HasCompactSupport.of_support_subset_isCompact
    (ht.image (continuous_const.add continuous_id : Continuous (fun z : Four => p + z)))
  intro z hz
  obtain ⟨h,h'⟩ := mul_ne_zero_iff.mp (show θ (z.1-p.1) * b (z.2-p.2) ≠ 0 from hz)
  exact ⟨z-p,⟨subset_tsupport θ h,subset_tsupport b h'⟩,add_sub_cancel _ _⟩

lemma cylinder_time (p : Four) (hθ : ContDiff ℝ ∞ θ) (hb : ContDiff ℝ ∞ b)
    (t : ℝ) (x : Space3) :
    Flux.partialD 0 (cylinder p θ b) (p + (t,x)) = deriv θ t * b x := by
  have he (s : ℝ) : cylinder p θ b (p + (t,x) + s • Flux.axis 0) =
      θ (t+s) * b x := by
    rw [show Flux.axis 0 = ((1:ℝ),(0:Space3)) from rfl]
    simp [cylinder,add_assoc]
  have hd := ((cylinder_smooth p hθ hb).differentiable (by simp)
    (p + (t,x))).hasFDerivAt.hasLineDerivAt (Flux.axis 0)
  simp only [HasLineDerivAt,he] at hd
  have ht := ((hθ.differentiable (by simp) (t+0)).hasDerivAt.comp (0:ℝ)
    ((hasDerivAt_id' (0:ℝ)).const_add t)).mul_const (b x)
  simp only [add_zero,mul_one,comp_def] at ht
  exact hd.unique ht

lemma cylinder_space (p : Four) (hθ : ContDiff ℝ ∞ θ) (hb : ContDiff ℝ ∞ b)
    (t : ℝ) (x : Space3) (k : Fin 3) :
    Flux.partialD k.succ (cylinder p θ b) (p + (t,x)) = θ t * gradient b k x := by
  have he (s : ℝ) : cylinder p θ b (p + (t,x) + s • Flux.axis k.succ) =
      θ t * b (x+s • Lie.dir k) := by
    rw [show Flux.axis k.succ = ((0:ℝ),Lie.dir k) by fin_cases k <;> rfl]
    simp [cylinder,add_assoc]
  have hd := ((cylinder_smooth p hθ hb).differentiable (by simp)
    (p + (t,x))).hasFDerivAt.hasLineDerivAt (Flux.axis k.succ)
  simp only [HasLineDerivAt,he] at hd
  have ht := (hb.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt (Lie.dir k)
  exact hd.unique (HasDerivAt.const_mul (θ t) ht)

lemma cylinder_one (p : Four) (hθ : θ =ᶠ[𝓝 0] fun _ => 1)
    (hb : b =ᶠ[𝓝 0] fun _ => 1) : cylinder p θ b =ᶠ[𝓝 p] fun _ => 1 := by
  have ht : Tendsto (fun z : Four => z.1-p.1) (𝓝 p) (𝓝 0) := by
    simpa using! (continuous_fst.sub (continuous_const (y := p.1))).tendsto p
  have hx : Tendsto (fun z : Four => z.2-p.2) (𝓝 p) (𝓝 0) := by
    simpa using! (continuous_snd.sub (continuous_const (y := p.2))).tendsto p
  filter_upwards [ht.eventually hθ,hx.eventually hb] with z ha hc
  simp only [cylinder,ha,hc,one_mul]

lemma cylinder_zero {p z : Four} (h : z.1-p.1 ∉ tsupport θ) (b : Space3 → ℝ) :
    cylinder p θ b =ᶠ[𝓝 z] fun _ => 0 := by
  have ht := (continuous_fst.sub (continuous_const (y := p.1))).tendsto z
  filter_upwards [ht.eventually (notMem_tsupport_iff_eventuallyEq.mp h)] with y hy
  change θ (y.1 - p.1) = 0 at hy
  simp [cylinder,hy]

/-- A time cutoff whose whole support lies in the ordered regime
and whose translate sees no other external event. -/
structure Fits (i : Fin n) (a : Four) (q : Points n) (θ : ℝ → ℝ) : Prop where
  room : ∀ t ∈ tsupport θ, ∀ j, |t| < (gaps a q j).1
  unique : ∀ j, (q j).1 - (q i).1 ∈ tsupport θ → j = i

variable {i : Fin n} {a : Four} {q : Points n}

lemma fit_exists (i : Fin n) (ha : 0 < a.1) (hq : ordered q) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ (θ =ᶠ[𝓝 0] fun _ => 1) ∧
      tsupport θ ⊆ Ioo (-ρ) ρ ∧ Fits i a q θ := by
  have hu : ∀ᶠ t : ℝ in 𝓝 0, ∀ j, (q j).1 - (q i).1 = t → j = i := by
    apply eventually_all.mpr
    intro j
    by_cases he : j = i
    · exact Eventually.of_forall fun _ _ => he
    have hn : (0:ℝ) ≠ (q j).1 - (q i).1 :=
      (sub_ne_zero.mpr (fun e => he (hq.injective e))).symm
    exact (eventually_ne_nhds hn).mono fun _ ht e => (ht e.symm).elim
  have ht := (time_room ((gaps_positive ha).mpr hq)).and hu
  obtain ⟨s,hs,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (Ioo_mem_nhds (neg_lt_zero.mpr hρ) hρ) ht)
  let f : ContDiffBump (0:ℝ) := ⟨s/2,s,half_pos hs,half_lt_self hs⟩
  have hc : tsupport f ⊆ Metric.closedBall 0 s := by rw [f.tsupport_eq]
  exact ⟨f,f.contDiff,f.hasCompactSupport,f.eventuallyEq_one,fun _ h => (he (hc h)).1,
    fun _ h => (he (hc h)).2.1,fun j h => (he (hc h)).2.2 j rfl⟩

lemma Fits.local_values (h : Fits i a q θ) (ht : θ =ᶠ[𝓝 0] fun _ => 1)
    (ho : b =ᶠ[𝓝 0] fun _ => 1) (j : Fin n) :
    cylinder (q i) θ b =ᶠ[𝓝 (q j)] fun _ => if i = j then 1 else 0 := by
  split_ifs with he
  · subst j
    exact cylinder_one _ ht ho
  exact cylinder_zero (fun e => he (h.unique j e).symm) b

lemma Fits.cut {Tag : Type} {r : Tag → ℕ} (h : Fits i a q θ) (u : Fin n → Fields.Args r)
    (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ) (ht : θ =ᶠ[𝓝 0] fun _ => 1)
    (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b) (ho : b =ᶠ[𝓝 0] fun _ => 1) :
    FlatCut (pack u q) (cylinder (q i) θ b) := by
  apply FlatCut.of_values (cylinder_smooth _ hθ hb) (cylinder_compact _ hc hk)
  intro z hz
  obtain ⟨j,rfl⟩ := mem_pack.mp hz
  exact ⟨_,h.local_values ht ho j⟩

end SpinGap.Pilot.ChargeBoundary
