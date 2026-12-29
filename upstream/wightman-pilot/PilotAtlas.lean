module

public import PilotLocality

@[expose] public section

/-! A two-point distribution with covariant indices contracted against
polarizations. The rotation axis is free. Use any admissible direction
to cross the equal-time slice, without choosing a preferred time. -/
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

abbrev Kernel (ι : Type) := ι → ι → Dist 1
abbrev Rep (ι : Type) := Axis → ℂ → ι → ι

/-- The analyticity clause involves only the explicit finite label action
on one fixed, ordinary test. A concrete constructor is given for the stress
tensor below, so that this clause is not a hypothesis on continuation. -/
structure Data {ι : Type} (W : Kernel ι) (R : Rep ι) : Prop where
  support : ∀ i j, Carriers.OnCompact (causal 1) (W i j)
  inverse : ∀ d z i, R d z (R d (-z) i) = i
  labels : ∀ d i j f, Differentiable ℂ (fun z => W (R d z i) (R d z j) f)
  boost : ∀ d (a : ℝ) i j (f : RawTest 1),
    W i j (pull (d.lift 1 a) f) = W (R d a i) (R d a j) f
  local_comm : ∀ i j (φ : SchwartzMap H4 ℂ), (∀ v ∈ tsupport φ, Spacelike v) →
    W i j (transform false φ) = W j i (transform true φ)

variable {ι : Type} {W : Kernel ι} {R : Rep ι}
    {d : Axis} {v : Space3} {t x : ℝ} {z : ℂ}

def north (W : Kernel ι) (v : Space3) (z : ℂ) (i j : ι) :=
  W i j (Residual.packet (Cone.cone 1) (tubeForm v z))

/-- Apply the inverse boost to the labels. Its parameter is constant
throughout one chart, independently of the point within that chart. -/
def rotated (W : Kernel ι) (R : Rep ι) (d : Axis) (θ : ℝ)
    (u : Space3) (r : ℝ) (w : ℂ) (i j : ι) :=
  W (R d (-(θ * Complex.I)) i) (R d (-(θ * Complex.I)) j)
    (Residual.packet (causal 1) (stripe d u r w))

def patch (W : Kernel ι) (R : Rep ι) (d : Axis) (v : Space3) (z : ℂ) (i j : ι) :=
  let x := longitudinal d v
  let u := transverse d v
  if 0 < x then rotated W R d (π/2) u x (-z) i j
  else rotated W R d (-(π/2)) u (-x) z i j

lemma north_real (W : Kernel ι) (d : Axis) (u : Space3) (t x : ℝ) (i j : ι) :
    north W (u + x • d.e) t i j = value (W i j) (gap d u t x) := by
  have he : tubeForm (u + x • d.e) t = Cone.exponent 1 (gap d u t x) := by
    rw [tubeForm,Tensor.pos,Tensor.clock,← Cone.affine]
    congr 1
    funext _
    simp [gap]
  rw [north,he]
  rfl

lemma rotated_real (h : Data W R) {r : ℝ} (hr : 0 < r) (u : Space3)
    (d : Axis) (θ s : ℝ) (i j : ι) :
    rotated W R d θ u r s i j =
    value (W (R d (-(θ * Complex.I)) i) (R d (-(θ * Complex.I)) j)) (gap d u r s) := by
  rw [rotated,value,euclideanTest,stripe_real]
  apply germ_eq (h.support _ _) (causal_closed 1)
  intro p hp
  have hi := stripe_interior d u (z := ↑s) (x := r) (by simpa)
  have hk := Cone.damping (gap_pos d u (x := s) hr)
  rw [stripe_real] at hi
  exact (Residual.packet_near hi hp).trans
    (Residual.packet_near hk (causal_sub 1 hp)).symm

/-- Arbitrary rotations in the time-axis plane on an ordered overlap. -/
theorem Data.ordered (h : Data W R) (d : Axis) {y : Points 1} {θ : ℝ}
    (hy : y ∈ positive 1) (hθ : |θ| < π) (hr : d.rotate y θ ∈ positive 1) (i j : ι) :
    value (W i j) (d.rotate y θ) =
    value (W (R d (θ * Complex.I) i) (R d (θ * Complex.I) j)) y :=
  d.rotate_value (h.support i j) hy hθ hr (h.labels d i j (euclideanTest y))
    (fun a => h.boost d a i j _)

theorem Data.transfer (h : Data W R) (d : Axis) {y : Points 1} {θ : ℝ}
    (hy : y ∈ positive 1) (hθ : |θ| < π) (hr : d.rotate y θ ∈ positive 1) (i j : ι) :
    value (W (R d (-(θ * Complex.I)) i) (R d (-(θ * Complex.I)) j)) (d.rotate y θ)
      = value (W i j) y := by
  rw [h.ordered d hy hθ hr,h.inverse,h.inverse]

lemma span (h : Data W R) (ht : 0 < t) (hx : longitudinal d v ≠ 0) (i j : ι) :
    patch W R d v t i j = north W v t i j := by
  let u := transverse d v
  let x := longitudinal d v
  have hu : dot d.e u = 0 := perp d v
  have he : north W v t i j = value (W i j) (gap d u t x) := by
    rw [← north_real,show u + x • d.e = v from assemble d v]
  rw [he]
  change (if 0 < x then rotated W R d (π/2) u x (-↑t) i j
    else rotated W R d (-(π/2)) u (-x) t i j) = _
  rcases lt_or_gt_of_ne hx with hn|hp
  · change x < 0 at hn
    have a : d.rotate (gap d u t x) (-(π/2)) = gap d u (-x) t := by simp [gap_rotation hu]
    have b : |-(π/2)| < π := by rw [abs_neg]; exact quarter_bound
    rw [ite_eq_right (not_lt_of_ge (le_of_lt hn)),rotated_real h (neg_pos.mpr hn),← a]
    exact h.transfer d (gap_pos d _ ht) b (a.symm ▸ gap_pos d _ (neg_pos.mpr hn)) i j
  · change 0 < x at hp
    have a : d.rotate (gap d u t x) (π/2) = gap d u x (-t) := by simp [gap_rotation hu]
    rw [ite_eq_left hp,← Complex.ofReal_neg,rotated_real h hp,← a]
    exact h.transfer d (gap_pos d _ ht) quarter_bound (a.symm ▸ gap_pos d _ hp) i j
lemma rotated_analytic (W : Kernel ι) (R : Rep ι) (d : Axis) (θ : ℝ) (u : Space3)
    (hz : |z.im| < x) (i j : ι) :
    AnalyticAt ℂ (fun w => rotated W R d θ u x w i j) z :=
  Residual.line_analytic (W _ _) z (stripe_interior d u hz)

theorem patch_analytic (W : Kernel ι) (R : Rep ι) (d : Axis) (v : Space3) (i j : ι) :
    AnalyticOnNhd ℂ (fun w => patch W R d v w i j) (strip (longitudinal d v)) := by
  intro z hz
  change |z.im| < |longitudinal d v| at hz
  by_cases h : 0 < longitudinal d v
  · simp only [patch,ite_eq_left h]
    have ha : |(-z).im| < longitudinal d v := by
      simpa only [Complex.neg_im,abs_neg,abs_of_pos h] using! hz
    exact (rotated_analytic W R d _ _ ha i j).comp
      (show AnalyticAt ℂ (fun z : ℂ => -z) z from analyticAt_id.neg)
  · simp only [patch,ite_eq_right h]
    rw [abs_of_nonpos (le_of_not_gt h)] at hz
    exact rotated_analytic W R d _ _ hz i j

lemma patch_tube (h : Data W R)
    (hz : 0 < z.re) (hs : z ∈ strip (longitudinal d v)) (i j : ι) :
    patch W R d v z i j = north W v z i j := by
  let H := {w : ℂ | 0 < w.re}
  let x := longitudinal d v
  have hx : x ≠ 0 := abs_pos.mp ((abs_nonneg z.im).trans_lt hs)
  have h1 : (1:ℂ) ∈ strip x ∩ H := by simp [H,strip,abs_pos.mpr hx]
  have hc : Convex ℝ H := (convex_Ioi (0:ℝ)).linear_preimage Complex.reLm
  have ha : AnalyticOnNhd ℂ (fun w => patch W R d v w i j) (strip x ∩ H) :=
    fun w hw => patch_analytic W R d v i j w hw.1
  have hb : AnalyticOnNhd ℂ (fun w => north W v w i j) (strip x ∩ H) :=
    fun w hw => Residual.line_analytic (W i j) w (tube_interior v hw.2)
  exact positive_identity ((strip_convex x).inter hc).isPreconnected h1 ha hb
    (fun _ ht => span h ht hx i j) (show z ∈ _ from ⟨hs,hz⟩)

/-- Two unrelated quantization directions yield the same value on
the whole common strip. There is no choice of a preferred direction. -/
theorem independent (h : Data W R) {d' : Axis}
    (hs : z ∈ strip (longitudinal d v)) (hs' : z ∈ strip (longitudinal d' v)) (i j : ι) :
    patch W R d v z i j = patch W R d' v z i j := by
  let x := longitudinal d v
  let x' := longitudinal d' v
  have hx : x ≠ 0 := abs_pos.mp ((abs_nonneg z.im).trans_lt hs)
  have hx' : x' ≠ 0 := abs_pos.mp ((abs_nonneg z.im).trans_lt hs')
  have h1 : (1:ℂ) ∈ strip x ∩ strip x' := by simp [strip,abs_pos.mpr hx,abs_pos.mpr hx']
  have ha : AnalyticOnNhd ℂ (fun w => patch W R d v w i j) (strip x ∩ strip x') :=
    fun w hw => patch_analytic W R d v i j w hw.1
  have hb : AnalyticOnNhd ℂ (fun w => patch W R d' v w i j) (strip x ∩ strip x') :=
    fun w hw => patch_analytic W R d' v i j w hw.2
  apply positive_identity ((strip_convex x).inter (strip_convex x')).isPreconnected h1 ha hb _
    (show z ∈ _ from ⟨hs,hs'⟩)
  exact fun _ ht => (span h ht hx i j).trans (span h ht hx' i j).symm

end SpinGap.Pilot.Pair
