module

public import ReehMain

@[expose] public section

/-! A single Schwartz response with a prescribed open positivity set.
No boundedness or regular boundary of the open set is required. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Criterion
open Profile Last Last.Bochner
open Corr (SpaceTest)
open Reeh
variable {f g : SpaceTest} {S : Set H4} {p : H4}

theorem smooth_window (hs : IsOpen S) :
    ∃ g : SpaceTest, (∀ p, (g p).im = 0) ∧ (∀ p ∈ S, 0 < (g p).re) ∧
      (∀ p ∉ S, g p = 0) := by
  obtain ⟨a,ha,hd,hr⟩ := hs.exists_contDiff_support_eq (n := ⊤)
  let c (n : ℕ) : ContDiffBump (0:H4) := ⟨n+1,n+2,by positivity,by linarith⟩
  let b (n : ℕ) : SpaceTest := testOfCompact _
    (Complex.ofRealCLM.contDiff.comp ((c n).contDiff.mul hd))
    (((c n).hasCompactSupport.mul_right (f' := a)).comp_left Complex.ofReal_zero)
  have he (n : ℕ) (p : H4) : b n p = ↑(c n p * a p) := rfl
  let D (p : H4) := SpinGap.pointEvaluation p
  refine ⟨series b,?_,?_,?_⟩
  · intro p
    apply series_real (D p)
    intro n
    change (b n p).im = 0
    rw [he,Complex.ofReal_im]
  · intro p hp
    apply series_positive (D p)
    · intro n
      change 0 ≤ (b n p).re
      rw [he,Complex.ofReal_re]
      exact mul_nonneg (c n).nonneg (hr (mem_range_self _)).1
    · obtain ⟨n,hn⟩ := exists_nat_gt ‖p‖
      have hc : p ∈ Metric.closedBall 0 (c n).rIn := by
        rw [Metric.mem_closedBall,dist_zero_right]
        exact hn.le.trans (le_add_of_nonneg_right zero_le_one)
      have hp' : a p ≠ 0 := by rwa [← Function.mem_support,ha]
      refine ⟨n,?_⟩
      change 0 < (b n p).re
      rw [he,Complex.ofReal_re,(c n).one_of_mem_closedBall hc,one_mul]
      exact lt_of_le_of_ne (hr (mem_range_self _)).1 (Ne.symm hp')
  · intro p hp
    have ha' : a p = 0 := by simpa only [← ha,Function.mem_support,not_not] using! hp
    have hb (n : ℕ) : D p (b n) = 0 := by
      change b n p = 0
      rw [he,ha',mul_zero,Complex.ofReal_zero]
    change D p (series b) = 0
    simp [series_apply,hb]

structure Mask (S : Set H4) (g : SpaceTest) : Prop where
  real : ∀ p, (response p g).im = 0
  positive : ∀ p ∈ S, 0 < (response p g).re
  outside : ∀ p ∉ S, response p g = 0

lemma scale_freq (p : H4) : scale (freq p) = p :=
  smul_inv_smul₀ (show 2*Real.pi ≠ 0 by positivity) p

lemma response_transform (g : SpaceTest) (p : H4) :
    response p (Bochner.transform g) = g (freq p) := by
  change (Bochner.transform.symm (Bochner.transform g)) (freq p) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem exists_mask (hs : IsOpen S) : ∃ g : SpaceTest, Mask S g := by
  obtain ⟨g,hg,hp,hz⟩ := smooth_window (hs.preimage scale_continuous)
  refine ⟨Bochner.transform g,?_,?_,?_⟩
  · intro p
    rw [response_transform]
    exact hg _
  · intro p hh
    rw [response_transform]
    apply hp
    rwa [mem_preimage,scale_freq]
  · intro p hh
    rw [response_transform]
    apply hz
    rwa [mem_preimage,scale_freq]

lemma Mask.nonneg (h : Mask S g) (p : H4) : 0 ≤ (response p g).re := by
  by_cases hp : p ∈ S
  · exact (h.positive p hp).le
  rw [h.outside p hp,Complex.zero_re]

theorem Mask.open_set (h : Mask S g) : IsOpen S := by
  have he : S = {p | 0 < (response p g).re} := by
    ext p
    refine ⟨h.positive p,fun hp => by_contra fun hn => ?_⟩
    change 0 < (response p g).re at hp
    exact (ne_of_gt hp) (by rw [h.outside p hn,Complex.zero_re])
  rw [he]
  exact isOpen_lt continuous_const (Complex.continuous_re.comp (response_continuous g))

end SpinGap.Pilot.Criterion
