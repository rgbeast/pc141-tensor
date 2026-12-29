module

public import WardGeometry

@[expose] public section

open scoped ContDiff

/-! The difference of two smooth time smearings of the same mass
has a compact primitive with controlled support. -/
open MeasureTheory Set Filter Topology Function
open scoped Real InnerProductSpace
noncomputable section
namespace SpinGap.Pilot.ChargeBoundary
open Profile Tube
variable {n : ℕ}

variable {r : ℝ} {α β : ℝ → ℝ}

lemma primitive_window (h : ContDiff ℝ ∞ α) (hs : support α ⊆ Ioo (-r) r)
    (hz : (∫ t, α t) = 0) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      tsupport f ⊆ Icc (-r) r ∧ deriv f = α := by
  let f (t : ℝ) := ∫ x in (-r)..t, α x
  have hd (t) : HasDerivAt f (α t) t :=
    intervalIntegral.integral_hasDerivAt_right (h.continuous.intervalIntegrable _ t)
      h.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuous.continuousAt
  have he : deriv f = α := funext fun t => (hd t).deriv
  have hc : ContDiff ℝ ∞ f :=
    contDiff_infty_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt,by rwa [he]⟩
  have hk : tsupport f ⊆ Icc (-r) r := by
    apply closure_minimal _ isClosed_Icc
    intro t ht
    constructor
    · by_contra! hn
      have ha : (∫ x in t..(-r), α x) = ∫ _ in t..(-r), (0:ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hn.le]
        intro x hx
        exact by_contra fun h₁ => not_lt.mpr hx.2 (hs h₁).1
      apply ht
      dsimp only [f]
      rw [intervalIntegral.integral_symm,ha]
      simp
    · by_contra! hn
      apply ht
      exact (intervalIntegral.integral_eq_integral_of_support_subset
        (show support α ⊆ Ioc (-r) t from fun _ hx => ⟨(hs hx).1, (hs hx).2.le.trans hn.le⟩)).trans hz
  exact ⟨f,hc,IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _) hk,hk,he⟩

lemma primitive_difference (hα : ContDiff ℝ ∞ α) (hαk : HasCompactSupport α)
    (hβ : ContDiff ℝ ∞ β) (hβk : HasCompactSupport β)
    (ha : tsupport α ⊆ Ioo (-r) r) (hb : tsupport β ⊆ Ioo (-r) r)
    (he : (∫ t, α t) = ∫ t, β t) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      tsupport f ⊆ Icc (-r) r ∧ deriv f = fun t => α t - β t := by
  apply primitive_window (hα.sub hβ)
  · intro t ht
    by_cases h : α t = 0
    · apply hb
      apply subset_tsupport
      intro h'
      exact ht (by simp [h,show β t = 0 from h'])
    exact ha (subset_tsupport _ h)
  rw [integral_sub (hα.continuous.integrable_of_hasCompactSupport hαk)
    (hβ.continuous.integrable_of_hasCompactSupport hβk),he,sub_self]

lemma window_bound (h : HasCompactSupport α) {a : ℝ} (ha : 0 < a)
    (hu : tsupport α ⊆ Ioo (-a) a) :
    ∃ r : ℝ, 0 < r ∧ r < a ∧ tsupport α ⊆ Ioo (-r) r := by
  by_cases he : (tsupport α).Nonempty
  · obtain ⟨t,ht,hm⟩ := IsCompact.exists_isMaxOn h he continuous_abs.continuousOn
    obtain ⟨r,hr,hra⟩ := exists_between (abs_lt.mpr (hu ht))
    exact ⟨r,(abs_nonneg _).trans_lt hr,hra,fun _ hx => abs_lt.mp ((hm hx).trans_lt hr)⟩
  exact ⟨a/2,half_pos ha,half_lt_self ha,fun x hx => (he ⟨x,hx⟩).elim⟩

end SpinGap.Pilot.ChargeBoundary
