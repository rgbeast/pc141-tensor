module

public import ChargeRim
public import ChargeAxial

@[expose] public section

/-! Continuous common germs on the compact spatial rim give the lateral
limit needed by the one-variable argument. -/
open MeasureTheory Set Filter Topology Function Metric
open scoped Real InnerProductSpace
noncomputable section
namespace SpinGap.Pilot.ChargeBoundary
open Profile Tube Wightman

/-- A common extension on a neighborhood of each weighted spatial point.
The continuation need only be continuous. -/
def Common (f : Space3 → ℝ) (G H : ℂ → Space3 → ℂ) : Prop :=
  ∀ x ∈ tsupport f, ∀ᶠ p in 𝓝 ((0:ℂ),x), ContinuousAt (uncurry H) p ∧
    (p.1.im ≠ 0 → G p.1 p.2 = H p.1 p.2)

theorem Common.limit {f : Space3 → ℝ} {G H : ℂ → Space3 → ℂ} (h : Common f G H)
    (hf : Continuous f) (hk : HasCompactSupport f) :
    lateral (fun z => ∫ x, f x • G z x) (∫ x, f x • H 0 x) := by
  let S := {p : ℂ × Space3 | ContinuousAt (uncurry H) p ∧
    (p.1.im ≠ 0 → G p.1 p.2 = H p.1 p.2)}
  have ht : ({0} : Set ℂ) ×ˢ tsupport f ⊆ interior S := by
    rintro ⟨z,x⟩ ⟨hz,hx⟩
    obtain rfl : z = 0 := hz
    exact mem_interior_iff_mem_nhds.mpr (h x hx)
  obtain ⟨u,w,hu,_,h0,hw,he⟩ := generalized_tube_lemma isCompact_singleton
    (show IsCompact (tsupport f) from hk) isOpen_interior ht
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds (h0 (mem_singleton _)))
  have hall (z) (hz : z ∈ closedBall (0:ℂ) r) (x) (hx : x ∈ tsupport f) : (z,x) ∈ S :=
    (he.trans interior_subset) ⟨hs hz,hw hx⟩
  have hc : ContinuousOn (uncurry H) (closedBall (0:ℂ) r ×ˢ tsupport f) :=
    fun p hp => (hall _ hp.1 _ hp.2).1.continuousWithinAt
  obtain ⟨M,hM⟩ := ((isCompact_closedBall _ r).prod hk).exists_bound_of_continuousOn hc
  have ha : ∀ᶠ z in 𝓝 (0:ℂ), z ∈ closedBall (0:ℂ) r := closedBall_mem_nhds _ hr
  have hi : ContinuousAt (fun z => ∫ x, f x • H z x) (0:ℂ) := by
    apply continuousAt_of_dominated (F := fun z x => f x • H z x) (bound := fun x => ‖f x‖ * M)
    · filter_upwards [ha] with z hz
      apply Continuous.aestronglyMeasurable
      apply continuous_iff_continuousAt.mpr
      intro x
      by_cases hx : x ∈ tsupport f
      · exact hf.continuousAt.smul ((hall z hz x hx).1.comp (f := fun t => (z,t))
          (continuousAt_const.prodMk continuousAt_id))
      apply (continuousAt_const (y := (0:ℂ))).congr
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with t ht'
      simp [ht']
    · filter_upwards [ha] with z hz
      filter_upwards with x
      rw [norm_smul]
      by_cases hx : f x = 0
      · simp [hx]
      exact mul_le_mul_of_nonneg_left (hM (z,x) ⟨hz,subset_tsupport f hx⟩) (norm_nonneg _)
    · exact (hf.integrable_of_hasCompactSupport hk).norm.mul_const M
    · filter_upwards with x
      by_cases hx : f x = 0
      · simp [hx,continuousAt_const]
      exact (continuousAt_const (y := f x)).fun_smul ((hall 0 ha.self_of_nhds x (subset_tsupport f hx)).1.comp
        (f := fun z => (z,x)) (continuousAt_id.prodMk continuousAt_const))
  apply (hi.tendsto.mono_left (nhdsWithin_le_nhds (s := {z : ℂ | z.im ≠ 0}))).congr'
  filter_upwards [ha.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hn
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : f x = 0
  · simp [hx]
  rw [(hall z hz x (subset_tsupport f hx)).2 hn]

end SpinGap.Pilot.ChargeBoundary
