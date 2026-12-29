module

public import PilotTensor

@[expose] public section

/-! Matching time and space readings with nonzero transverse separation
allowed. A genuine complex germ at t = 0 is constructed in the spatial
chart. The two labels denote a fixed transverse tensor index paired
with the time direction and the chosen spatial axis. -/
open Set Filter Topology Matrix
open scoped Real Matrix ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Tensor
open Profile Pairing Tube

def gap (d : Axis) (u : Space3) (t x : ℝ) : Points 1 :=
  fun _ => (t, u + x • d.e)

lemma gap_pos (d : Axis) (u : Space3) {t x : ℝ} (ht : 0 < t) :
    gap d u t x ∈ positive 1 := fun _ => ht

variable {d : Axis} {u : Space3} {t x : ℝ} {W : PairDist 1}

lemma gap_rotation (hu : dot d.e u = 0) (t x θ : ℝ) :
    d.rotate (gap d u t x) θ =
      gap d u (Real.cos θ * t + Real.sin θ * x) (Real.cos θ * x - Real.sin θ * t) := by
  funext i
  refine Prod.ext ?_ ?_
  · rw [Axis.rotate_time]
    simp only [gap,dot_add',dot_scale',hu,d.unit,mul_one,zero_add]
  · rw [Axis.rotate_space]
    simp only [gap,dot_add',dot_scale',hu,d.unit,mul_one,zero_add]
    rw [add_assoc,← add_smul]
    congr 2
    ring

lemma quarter_bound : |π/2| < π := by
  rw [abs_of_pos (by positivity)]
  linarith [Real.pi_pos]

def time (W : PairDist 1) (d : Axis) (u : Space3) (t x : ℝ) : Block :=
  schwinger W (gap d u t x)

theorem turn_pos (h : RealData d W) (hu : dot d.e u = 0) (ht : 0 < t) (hx : 0 < x) :
    time W d u x (-t) = act J (time W d u t x) := by
  have he : d.rotate (gap d u t x) (π/2) = gap d u x (-t) := by
    simp [gap_rotation hu]
  have hp : d.rotate (gap d u t x) (π/2) ∈ positive 1 :=
    he.symm ▸ gap_pos d u hx
  simpa only [time,he,rotation_quarter] using! h.rotated (gap_pos d u ht) quarter_bound hp

theorem turn_neg (h : RealData d W) (hu : dot d.e u = 0) (ht : 0 < t) (hx : x < 0) :
    time W d u (-x) t = act J (time W d u t x) := by
  have he : d.rotate (gap d u t x) (-(π/2)) = gap d u (-x) t := by
    simp [gap_rotation hu]
  have hp : d.rotate (gap d u t x) (-(π/2)) ∈ positive 1 :=
    he.symm ▸ gap_pos d u (neg_pos.mpr hx)
  have hb : |-(π/2)| < π := by rw [abs_neg]; exact quarter_bound
  simpa only [time,he,rotation_neg_quarter,act_neg] using! h.rotated (gap_pos d u ht) hb hp

/-- Spatial quantization is defined whenever x ≠ 0, even when the two
insertions have the same Euclidean time. The two orientations have
opposite signs for a single insertion and coincide on a pair. -/
def space (W : PairDist 1) (d : Axis) (u : Space3) (t x : ℝ) : Block :=
  if 0 < x then act J (time W d u x (-t)) else act J (time W d u (-x) t)

theorem overlap (h : RealData d W) (hu : dot d.e u = 0) (ht : 0 < t) (hx : x ≠ 0) :
    space W d u t x = time W d u t x := by
  rcases lt_or_gt_of_ne hx with h'|h'
  · rw [space,ite_eq_right (not_lt_of_ge (le_of_lt h')),turn_neg h hu ht h',twice]
  · rw [space,ite_eq_left h',turn_pos h hu ht h',twice]

/-- Simultaneously reversing both coordinates in the plane preserves
the pair block (the half-turn acts as minus identity on each label). -/
theorem space_half_turn (W : PairDist 1) (d : Axis) (u : Space3)
    (t : ℝ) (hx : x ≠ 0) : space W d u (-t) (-x) = space W d u t x := by
  rcases lt_or_gt_of_ne hx with h'|h'
  · rw [space,space,ite_eq_left (neg_pos.mpr h'),ite_eq_right (not_lt_of_ge (le_of_lt h')),neg_neg]
  · rw [space,space,ite_eq_right (not_lt_of_ge (le_of_lt (neg_neg_of_pos h'))),ite_eq_left h',neg_neg]

theorem overlap_south (h : RealData d W) (hu : dot d.e u = 0) (ht : t < 0) (hx : x ≠ 0) :
    space W d u t x = time W d u (-t) (-x) :=
  (space_half_turn W d u t hx).symm.trans
    (overlap h hu (neg_pos.mpr ht) (neg_ne_zero.mpr hx))
/-- A unit spatial component is no larger than the energy in the true
cone. This would be false for a general unit direction if only the
coordinate (sup norm) cone were used. -/
lemma component_le (d : Axis) {q : Four} (hq : future q) :
    |dot d.e q.2| ≤ q.1 := by
  have h := Spectrum.sq_nonneg (q.2 + (-dot d.e q.2) • d.e)
  rw [Spectrum.sq,dot_add',dot_scale',dot_swap _ q.2,dot_add',dot_scale',
    dot_swap q.2 d.e,dot_swap _ d.e,dot_add',dot_scale',d.unit] at h
  have hq' := hq.2
  rw [mink] at hq'
  rw [← abs_of_nonneg hq.1,sq_le_sq.symm]
  nlinarith

/-- Complex displacement along the new spatial axis after the turn. -/
def stripe (d : Axis) (u : Space3) (x : ℝ) (z : ℂ) :=
  Residual.line (Cone.exponent 1 (gap d u x 0))
    (Cone.exponent 1 (gap d 0 0 1)) z

lemma stripe_re (d : Axis) (u : Space3) (x : ℝ) (z : ℂ) (p : Points 1) :
    (stripe d u x z p).re = -(x * (p 0).1) - z.im * dot d.e (p 0).2 := by
  simp only [stripe,Residual.line,_root_.add_apply,_root_.smul_apply,
    smul_eq_mul,Complex.add_re,Complex.mul_re,Cone.exponent_re,Cone.exponent_im]
  simp [Cone.temporal,Cone.positional,gap,sub_eq_add_neg]

lemma stripe_interior (d : Axis) (u : Space3) {z : ℂ} (hz : |z.im| < x) :
    stripe d u x z ∈ Residual.interior (causal 1) := by
  refine ⟨x - |z.im|,sub_pos.mpr hz,fun p hp => ?_⟩
  have hq := hp 0
  have hs := causal_sub 1 hp 0
  have hn : ‖p‖ ≤ (p 0).1 := by
    apply (pi_norm_le_iff_of_nonneg hq.1).mpr
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi,Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg hq.1,max_eq_left hs]
  have hb := (neg_abs_le (z.im * dot d.e (p 0).2))
  rw [abs_mul] at hb
  rw [stripe_re]
  linarith [mul_le_mul_of_nonneg_left (component_le d hq) (abs_nonneg z.im),
    mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hz.le)]

lemma stripe_real (d : Axis) (u : Space3) (x t : ℝ) :
    stripe d u x t = Cone.exponent 1 (gap d u x t) := by
  rw [stripe,← Cone.affine]
  congr 1
  funext _
  simp [gap]

def spatialRaw (W : PairDist 1) (d : Axis) (u : Space3) (x : ℝ) (z : ℂ) : Block :=
  read W (Residual.packet (causal 1) (stripe d u x z))

lemma spatialRaw_real (h : RealData d W) (u : Space3) (hx : 0 < x) (t : ℝ) :
    spatialRaw W d u x t = raw W (gap d u x t) := by
  apply Matrix.ext
  intro i j
  apply germ_eq (h.support i j) (causal_closed 1)
  intro p hp
  have hi := stripe_interior d u (z := ↑t) (x := x) (by simpa)
  have hk := Cone.damping (gap_pos d u (x := t) hx)
  rw [stripe_real] at hi ⊢
  exact (Residual.packet_near hi hp).trans
    (Residual.packet_near hk (causal_sub 1 hp)).symm

lemma spatialRaw_analytic (W : PairDist 1) (d : Axis) (u : Space3)
    {z : ℂ} (hz : |z.im| < x) (i j : I2) :
    AnalyticAt ℂ (fun w => spatialRaw W d u x w i j) z :=
  Residual.line_analytic (W i j) z (stripe_interior d u hz)
lemma analytic_act (A : Block) {f : ℂ → Block} {z : ℂ}
    (hf : ∀ i j, AnalyticAt ℂ (fun w => f w i j) z) (i j : I2) :
    AnalyticAt ℂ (fun w => act A (f w) i j) z := by
  have h (l : I2) : AnalyticAt ℂ (fun w => (A * f w) i l) z := by
    simp only [Matrix.mul_apply,Fin.sum_univ_two]
    exact (analyticAt_const.mul (hf 0 l)).add (analyticAt_const.mul (hf 1 l))
  change AnalyticAt ℂ (fun w => ∑ k, (A * f w) i k * Aᵀ k j) z
  simp only [Fin.sum_univ_two]
  exact ((h 0).mul analyticAt_const).add ((h 1).mul analyticAt_const)

/-- The continuation in complex Euclidean time. Only the open strip
below is used. Outside it there is no asserted meaning to this formula. -/
def chart (W : PairDist 1) (d : Axis) (u : Space3) (x : ℝ) (z : ℂ) : Block :=
  if 0 < x then act J (act wick (spatialRaw W d u x (-z)))
    else act J (act wick (spatialRaw W d u (-x) z))

def strip (x : ℝ) := {z : ℂ | |z.im| < |x|}

lemma chart_real (h : RealData d W) (u : Space3) (hx : x ≠ 0) (t : ℝ) :
    chart W d u x t = space W d u t x := by
  rcases lt_or_gt_of_ne hx with h'|h'
  · rw [chart,space,ite_eq_right (not_lt_of_ge (le_of_lt h')),ite_eq_right (not_lt_of_ge (le_of_lt h')),spatialRaw_real h u (neg_pos.mpr h')]
    rfl
  · rw [chart,space,ite_eq_left h',ite_eq_left h',← Complex.ofReal_neg,spatialRaw_real h u h']
    rfl

theorem chart_analytic (W : PairDist 1) (d : Axis) (u : Space3) (x : ℝ) (i j : I2) :
    AnalyticOnNhd ℂ (fun z => chart W d u x z i j) (strip x) := by
  intro z hz
  change |z.im| < |x| at hz
  by_cases h : 0 < x
  · simp only [chart,ite_eq_left h]
    have ha : |(-z).im| < x := by simpa only [Complex.neg_im,abs_neg,abs_of_pos h] using! hz
    apply analytic_act
    apply analytic_act
    intro k l
    exact (spatialRaw_analytic W d u ha k l).comp
      (show AnalyticAt ℂ (fun z : ℂ => -z) z from analyticAt_id.neg)
  · simp only [chart,ite_eq_right h]
    rw [abs_of_nonpos (le_of_not_gt h)] at hz
    exact analytic_act J (analytic_act wick (spatialRaw_analytic W d u hz)) i j

theorem chart_reflection (h : RealData d W) (hu : dot d.e u = 0)
    (hx : 0 < x) (ht : 0 < t) :
    timeSign * time W d u x (-t) = act J (spaceSign * time W d u t x) := by
  rw [turn_pos h hu ht hx,reflected_turn]

/-- Pair continuation across zero time at nonzero longitudinal distance.
The negative-time expression is in the *same* ordering rotated by π.
A change of operator order is a separate locality question. -/
theorem chart_bridge (h : RealData d W) (hu : dot d.e u = 0) (hx : x ≠ 0) :
    (∀ i j, AnalyticOnNhd ℂ (fun z => chart W d u x z i j) (strip x)) ∧
    (∀ t : ℝ, 0 < t → chart W d u x t = time W d u t x) ∧
    (∀ t : ℝ, t < 0 → chart W d u x t = time W d u (-t) (-x)) ∧
    chart W d u x 0 = space W d u 0 x := by
  refine ⟨chart_analytic W d u x,fun t ht => ?_,fun t ht => ?_,?_⟩
  · rw [chart_real h u hx,overlap h hu ht hx]
  · rw [chart_real h u hx,overlap_south h hu ht hx]
  · simpa using! chart_real h u hx 0
lemma strip_convex (x : ℝ) : Convex ℝ (strip x) := by
  intro z hz w hw a b ha hb hab
  change |z.im| < |x| at hz
  change |w.im| < |x| at hw
  change |(a • z + b • w).im| < |x|
  have lo : -(a*|x| + b*|x|) < a*z.im + b*w.im := by
    rcases ha.eq_or_lt with rfl|ha'
    · simpa [show b = 1 from by linarith] using! (abs_lt.mp hw).1
    linarith only [mul_lt_mul_of_pos_left (abs_lt.mp hz).1 ha',
      mul_le_mul_of_nonneg_left (abs_lt.mp hw).1.le hb]
  have hi : a*z.im + b*w.im < a*|x| + b*|x| := by
    rcases ha.eq_or_lt with rfl|ha'
    · simpa [show b = 1 from by linarith] using! (abs_lt.mp hw).2
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (abs_lt.mp hz).2 ha')
      (mul_le_mul_of_nonneg_left (abs_lt.mp hw).2.le hb)
  rw [← add_mul,hab,one_mul] at lo hi
  simpa [Complex.real_smul] using! abs_lt.mpr ⟨lo,hi⟩

lemma positive_identity {V : Set ℂ} (hc : IsPreconnected V) (hone : (1:ℂ) ∈ V)
    {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f V) (hg : AnalyticOnNhd ℂ g V)
    (he : ∀ t : ℝ, 0 < t → f t = g t) : EqOn f g V := by
  apply hf.eqOn_of_preconnected_of_mem_closure hg hc hone
  rw [Metric.mem_closure_iff]
  intro ε hε
  let b := 1 + ε/2
  have hb : 1 < b := by dsimp [b]; linarith
  refine ⟨↑b,⟨he b (zero_lt_one.trans hb),?_⟩,?_⟩
  · simpa [mem_singleton_iff] using! hb.ne'
  · rw [dist_comm,dist_eq_norm,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hb)]
    dsimp [b]
    linarith

theorem chart_unique (h : RealData d W) (hu : dot d.e u = 0) (hx : x ≠ 0)
    {f : ℂ → ℂ} (i j : I2) (hf : AnalyticOnNhd ℂ f (strip x))
    (he : ∀ t : ℝ, 0 < t → f t = time W d u t x i j) :
    EqOn f (fun z => chart W d u x z i j) (strip x) := by
  have h1 : (1:ℂ) ∈ strip x := by simpa [strip] using! abs_pos.mpr hx
  apply positive_identity (strip_convex x).isPreconnected h1 hf (chart_analytic W d u x i j)
  intro t ht
  rw [he t ht,(chart_bridge h hu hx).2.1 _ ht]

end SpinGap.Pilot.Tensor
