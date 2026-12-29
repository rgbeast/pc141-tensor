module

public import WardTest

@[expose] public section

open scoped ContDiff

/-! The lateral derivatives and changes of plateau have supports
spacelike to the central test. -/
open MeasureTheory Set Filter Topology Function
open scoped Real InnerProductSpace
noncomputable section
namespace SpinGap.Pilot.ChargeBoundary
open Profile Tube
variable {n : ℕ}

open Wightman
open Corr (SpaceTest)
variable {a r : ℝ} {b c : Space3 → ℝ} {α : ℝ → ℝ}

lemma exterior_window {t : ℝ} {y : Space3} {z : H4} (ht : t ∈ Icc (-a) a)
    (hy : r ≤ ‖Pairing.vec y‖) (hz : z ∈ NearZero ((r-a)/3)) :
    Last.square (Last.pos (t,y)-z) < 0 := by
  have he : Last.spatial (Last.pos (t,y)-z) = Pairing.vec y - Last.spatial z := by
    ext j
    fin_cases j <;> rfl
  have h₁ : |t - z 3| < a + (r-a)/3 :=
    (abs_sub _ _).trans_lt (add_lt_add_of_le_of_lt (abs_le.mpr ht) hz.1)
  have h₂ : a + (r-a)/3 < ‖Pairing.vec y - Last.spatial z‖ := by
    linarith [norm_sub_norm_le (Pairing.vec y) (Last.spatial z),hz.2,norm_nonneg (Last.spatial z)]
  rw [Last.square,he,sub_neg]
  change (t - z 3)^2 < _
  exact sq_lt_sq.mpr ((h₁.trans h₂).trans_le (le_abs_self _))

lemma stress_support (hs : ContDiff ℝ ∞ α) (hc : HasCompactSupport α)
    (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b) {x : H4}
    (hx : x ∈ tsupport (stressTest α b hs hc hb hk)) :
    x 3 ∈ tsupport α ∧ (x 0,x 1,x 2) ∈ tsupport b := by
  have hm : MapsTo Last.pos.symm (support (stressTest α b hs hc hb hk))
      (tsupport α ×ˢ tsupport b) := by
    intro z hz
    change stressTest α b hs hc hb hk z ≠ 0 at hz
    rw [stress_test_value] at hz
    obtain ⟨ht,hy⟩ := mul_ne_zero_iff.mp hz
    exact ⟨subset_tsupport _ (Complex.ofReal_ne_zero.mp ht),
      subset_tsupport _ (Complex.ofReal_ne_zero.mp hy)⟩
  have hm' := hm.closure Last.pos.symm.continuous
  rw [((isClosed_tsupport α).prod (isClosed_tsupport b)).closure_eq] at hm'
  exact hm' hx

lemma Plateau.near (h : Plateau b r) {y : Space3} (hy : ‖Pairing.vec y‖ < r) :
    b =ᶠ[𝓝 y] fun _ => 1 := by
  have hm : ‖Pairing.basisChange.symm y‖ < r := hy
  filter_upwards [Pairing.basisChange.symm.continuous.norm.continuousAt.eventually
    (gt_mem_nhds hm)] with z hz
  exact h z hz.le

lemma Plateau.gradient (h : Plateau b r) (k : Fin 3) {x : Space3}
    (hx : x ∈ tsupport (gradient b k)) : r ≤ ‖Pairing.vec x‖ := by
  by_contra! hn
  apply (notMem_tsupport_iff_eventuallyEq.mpr _ : x ∉ tsupport (ChargeBoundary.gradient b k)) hx
  filter_upwards [(h.near hn).fderiv (𝕜 := ℝ)] with y hy
  simp [ChargeBoundary.gradient,hy]

lemma exterior_test (hs : ContDiff ℝ ∞ α) (hc : HasCompactSupport α)
    (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b)
    (hu : tsupport α ⊆ Icc (-a) a) (ho : ∀ x ∈ tsupport b, r ≤ ‖Pairing.vec x‖)
    {ψ : SpaceTest} (hv : tsupport ψ ⊆ NearZero ((r-a)/3)) :
    Separate (stressTest α b hs hc hb hk) ψ := by
  intro x hx z hz
  obtain ⟨ht,hx'⟩ := stress_support hs hc hb hk hx
  have h := exterior_window (hu ht) (ho _ hx') (hv hz)
  change Last.square (Last.pos (Last.pos.symm x)-z) < 0 at h
  rwa [Last.pos.apply_symm_apply] at h

lemma test_spatial_difference (hs : ContDiff ℝ ∞ α) (hc : HasCompactSupport α)
    (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b)
    (hc' : ContDiff ℝ ∞ c) (hk' : HasCompactSupport c) :
    stressTest α b hs hc hb hk - stressTest α c hs hc hc' hk' =
      stressTest α (fun x => b x - c x) hs hc (hb.sub hc')
        (by simp only [sub_eq_add_neg]; exact hk.add hk'.neg) := by
  apply SchwartzMap.ext
  intro z
  rw [sub_apply,stress_test_value,stress_test_value,stress_test_value,
    Complex.ofReal_sub,mul_sub]

lemma plateau_difference (h : Plateau b r) (g : Plateau c r) {x : Space3}
    (hx : x ∈ tsupport (fun y => b y - c y)) : r ≤ ‖Pairing.vec x‖ := by
  by_contra! hn
  apply (notMem_tsupport_iff_eventuallyEq.mpr _ : x ∉ tsupport (fun y => b y - c y)) hx
  filter_upwards [h.near hn,g.near hn] with y hy hz
  simp [hy,hz]

end SpinGap.Pilot.ChargeBoundary
