module

public import ChargeAffine
public import ChargeOriginal

@[expose] public section

/-! The two half-strips and their weak jump use a single function
of complex time, with a concrete formula for its derivative. -/
open MeasureTheory Set Filter Topology Function
open scoped Real InnerProductSpace
noncomputable section
namespace SpinGap.Pilot.ChargeBoundary
open Profile Tube Residual Wightman
variable {n : ℕ} {i : Fin n} {y : Points n}

def GoodWidth (i : Fin n) (y : Points n) (r : ℝ) : Prop :=
  ∀ before : Bool, ∀ s ∈ Ioo (0:ℝ) r, ∀ v,
    short i before (Cone.exponent n y) s v ∈ Residual.interior (carrier n)

theorem width (i : Fin n) {y : Points n} (hy : y ∈ positive n) :
    ∃ r : ℝ, 0 < r ∧ GoodWidth i y r := by
  have ha := Cone.damping hy
  obtain ⟨r,hr,he⟩ := Metric.mem_nhdsWithin_iff.mp
    ((short_interior i true ha).and (short_interior i false ha))
  refine ⟨r,hr,?_⟩
  intro before s hs
  have h : s ∈ Metric.ball (0:ℝ) r ∩ Ioi 0 :=
    ⟨by rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos hs.1]; exact hs.2,hs.1⟩
  cases before
  · exact (he h).2
  · exact (he h).1

def side (W : Dist (n+1)) (i : Fin n) (before : Bool) (y : Points n)
    (b : Space3 → ℝ) :=
  average (Cone.cone (n+1)) W b (base i before (Cone.exponent n y)) (slope i before)

lemma side_apply (W : Dist (n+1)) (i : Fin n) (before : Bool) (y : Points n)
    (b : Space3 → ℝ) (z : ℂ) :
    side W i before y b z =
      spatial b (reading W i before (Cone.exponent n y) (depth before z)) z.re := by
  simp only [side,average,spatial,reading,full_line]

def velocityCharge (U V : Dist (n+1)) (i : Fin n) (y : Points n) (b : Space3 → ℝ) :=
  charge (Joint.partialD (slope i true) U) (Joint.partialD (slope i false) V) i y b

variable {r : ℝ} {b : Space3 → ℝ} {z : ℂ}

theorem GoodWidth.side_deriv (h : GoodWidth i y r) (W : Dist (n+1)) (before : Bool)
    (hb : Continuous b) (hk : HasCompactSupport b) (hz : depth before z ∈ Ioo (0:ℝ) r) :
    HasDerivAt (side W i before y b)
      (side (Joint.partialD (slope i before) W) i before y b z) z := by
  apply average_deriv W hb hk (base_cont i before _)
  have hc : Continuous (depth before) := by
    cases before
    · exact Complex.continuous_im
    · exact Complex.continuous_im.neg
  filter_upwards [(hc.continuousAt (x := z)).eventually (isOpen_Ioo.mem_nhds hz)] with w hw
  intro x
  rw [← full_line]
  exact extract_interior i.succ (h before _ hw _)

theorem GoodWidth.hol (h : GoodWidth i y r) (U V : Dist (n+1))
    (hb : Continuous b) (hk : HasCompactSupport b) (hz : z.im ≠ 0) (hr : |z.im| < r) :
    HasDerivAt (charge U V i y b) (velocityCharge U V i y b z) z := by
  rcases lt_or_gt_of_ne hz with hn|hp
  · have hd : depth true z ∈ Ioo (0:ℝ) r :=
      ⟨neg_pos.mpr hn,by rw [abs_of_neg hn] at hr; exact hr⟩
    have he : velocityCharge U V i y b z =
        side (Joint.partialD (slope i true) U) i true y b z := by
      rw [velocityCharge,charge,ite_eq_left hn,side_apply]
      rfl
    rw [he]
    apply (h.side_deriv U true hb hk hd).congr_of_eventuallyEq
    filter_upwards [Complex.continuous_im.continuousAt.eventually (gt_mem_nhds hn)] with w hw
    rw [charge,ite_eq_left hw,side_apply]
    rfl
  · have hd : depth false z ∈ Ioo (0:ℝ) r :=
      ⟨hp,by rw [abs_of_pos hp] at hr; exact hr⟩
    have he : velocityCharge U V i y b z =
        side (Joint.partialD (slope i false) V) i false y b z := by
      rw [velocityCharge,charge,ite_eq_right (not_lt_of_ge (le_of_lt hp)),side_apply]
      rfl
    rw [he]
    apply (h.side_deriv V false hb hk hd).congr_of_eventuallyEq
    filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hp)] with w hw
    rw [charge,ite_eq_right (not_lt.mpr (le_of_lt hw)),side_apply]
    rfl

end SpinGap.Pilot.ChargeBoundary
