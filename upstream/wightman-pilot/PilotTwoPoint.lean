module

public import PilotExchange

@[expose] public section

/-! A single continuation on the time plane slit along the two timelike
rays. It covers every separated Euclidean pair, including pure spatial
separation orthogonal to any one chosen coordinate direction. -/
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

variable {ι : Type} {W : Kernel ι} {R : Rep ι}
    {d : Axis} {v : Space3} {t x : ℝ} {z : ℂ}

def radius (v : Space3) := Real.sqrt (dot v v)
lemma radius_nn (v : Space3) : 0 ≤ radius v := Real.sqrt_nonneg _
lemma radius_sq (v : Space3) : radius v ^ 2 = dot v v := Real.sq_sqrt (Spectrum.sq_nonneg v)

lemma radius_neg (v : Space3) : radius (-v) = radius v := by
  simp only [radius,dot_neg',dot_neg'',neg_neg]
lemma radius_zero : radius 0 = 0 := by simp [radius,dot]
lemma radius_pos (h : v ≠ 0) : 0 < radius v := by
  apply lt_of_le_of_ne (radius_nn v)
  intro he
  have hq : future (radius v,v) := ⟨radius_nn v,by
    change 0 ≤ radius v * radius v - dot v v
    rw [← pow_two,radius_sq,sub_self]⟩
  exact h (congrArg Prod.snd (cone_tip hq.2 he.symm))
lemma abs_long_le (d : Axis) (v : Space3) : |longitudinal d v| ≤ radius v := by
  apply Tensor.component_le d (q := (radius v,v))
  refine ⟨radius_nn v,?_⟩
  change 0 ≤ radius v * radius v - dot v v
  rw [← pow_two,radius_sq,sub_self]

def radial (v : Space3) : Axis :=
  if h : v = 0 then alongX else
    ⟨(radius v)⁻¹ • v,by
      have h₀ := (radius_pos h).ne'
      rw [dot_scal,dot_scale',← radius_sq]
      field_simp⟩

lemma radial_axis (v : Space3) : longitudinal (radial v) v = radius v := by
  by_cases hv : v = 0
  · simp [hv,longitudinal,dot,radius_zero]
  have h₀ := (radius_pos hv).ne'
  simp only [radial,dite_eq_right hv,longitudinal,dot_scal,← radius_sq]
  field_simp

/-- The excluded timelike separations form two rays on the imaginary
Euclidean-time axis. No assertion is made on the light cone. -/
def slit (v : Space3) := {z : ℂ | 0 < z.re ∨ z.re < 0 ∨ |z.im| < radius v}

/-- With positive real part use the original ordering. With negative
real part use the opposite order. With zero real part use radial spatial
quantization. Only values in `slit v` have specified meaning. -/
def continued (W : Kernel ι) (R : Rep ι) (v : Space3) (z : ℂ) (i j : ι) : ℂ :=
  if 0 < z.re then north W v z i j else
  if z.re < 0 then north W (-v) (-z) j i else patch W R (radial v) v z i j

lemma from_north (W : Kernel ι) (R : Rep ι) (v : Space3)
    (hz : 0 < z.re) (i j : ι) :
    continued W R v z i j = north W v z i j := ite_eq_left hz

lemma from_south (W : Kernel ι) (R : Rep ι) (v : Space3)
    (hz : z.re < 0) (i j : ι) :
    continued W R v z i j = north W (-v) (-z) j i := by
  rw [continued,ite_eq_right (not_lt_of_ge (le_of_lt hz)),ite_eq_left hz]

theorem from_patch (h : Data W R) (hz : z ∈ strip (longitudinal d v)) (i j : ι) :
    continued W R v z i j = patch W R d v z i j := by
  rcases lt_trichotomy 0 z.re with hn|he|hs
  · rw [from_north _ _ _ hn,patch_tube h hn hz]
  · have hr : z ∈ strip (longitudinal (radial v) v) := by
      rw [radial_axis,strip,mem_ofPred_eq,abs_of_nonneg (radius_nn v)]
      exact lt_of_lt_of_le hz (abs_long_le _ _)
    rw [continued,← he,ite_eq_right (lt_irrefl _),ite_eq_right (lt_irrefl _)]
    exact independent h hr hz i j
  · have hh : -z ∈ strip (longitudinal d (-v)) := by
      simpa only [strip,mem_ofPred_eq,longitudinal_neg,Complex.neg_im,abs_neg] using! hz
    have hp : 0 < (-z).re := by rw [Complex.neg_re]; exact neg_pos.mpr hs
    rw [from_south _ _ _ hs,exchange h hz,patch_tube h hp hh]

lemma radial_strip (hz : |z.im| < radius v) :
    z ∈ strip (longitudinal (radial v) v) := by
  rwa [radial_axis,strip,mem_ofPred_eq,abs_of_nonneg (radius_nn v)]

theorem swap (h : Data W R) (hz : z ∈ slit v) (i j : ι) :
    continued W R v z i j = continued W R (-v) (-z) j i := by
  rcases hz with hn|hs|hc
  · rw [from_north _ _ _ hn,from_south _ _ _ (by simpa using! hn : (-z).re < 0),neg_neg,neg_neg]
  · rw [from_south _ _ _ hs,from_north _ _ _ (by simpa using! hs : 0 < (-z).re)]
  · have h' : -z ∈ strip (longitudinal (radial v) (-v)) := by
      simpa only [strip,mem_ofPred_eq,longitudinal_neg,Complex.neg_im,abs_neg] using! radial_strip hc
    rw [from_patch h (radial_strip hc),exchange h (radial_strip hc),from_patch h h']

theorem analytic (h : Data W R) (v : Space3) (i j : ι) :
    AnalyticOnNhd ℂ (fun z => continued W R v z i j) (slit v) := by
  have ha (v : Space3) (i j : ι) {w : ℂ} (hw : 0 < w.re) :
      AnalyticAt ℂ (fun z => north W v z i j) w :=
    Residual.line_analytic (W i j) w (tube_interior v hw)
  intro z hz
  rcases hz with hn|hs|hc
  · apply (ha v i j hn).congr
    filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hn)] with w hw
    exact (from_north W R v hw i j).symm
  · have h' : 0 < (-z).re := by simpa using! hs
    apply ((ha (-v) j i h').comp
      (show AnalyticAt ℂ (fun w : ℂ => -w) z from analyticAt_id.neg)).congr
    filter_upwards [Complex.continuous_re.continuousAt.eventually (gt_mem_nhds hs)] with w hw
    exact (from_south W R v hw i j).symm
  · apply (patch_analytic W R (radial v) v i j z (radial_strip hc)).congr
    filter_upwards [Complex.continuous_im.abs.continuousAt.eventually (gt_mem_nhds hc)] with w hw
    exact (from_patch h (radial_strip hw) i j).symm

lemma euclidean_mem {t : ℝ} (h : t ≠ 0 ∨ v ≠ 0) : (t:ℂ) ∈ slit v := by
  rcases h with ht|hv
  · rcases lt_or_gt_of_ne ht with h|h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
  · right; right
    simpa using! radius_pos hv

end SpinGap.Pilot.Pair
