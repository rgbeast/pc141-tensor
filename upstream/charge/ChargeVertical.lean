module

public import ChargeKernel

@[expose] public section

open scoped ContDiff

/-! A lateral derivative limit suffices to complete the one-variable
calculation for a compact time cutoff. No boundary value for the charge
at the selected field is assumed. -/
open MeasureTheory Set Filter Topology Function
open scoped Real
noncomputable section
namespace SpinGap.Pilot.ChargeBoundary
variable {g v : ℂ → ℂ} {Q c : ℂ} {R : ℝ} {θ : ℝ → ℝ}

def lateral (v : ℂ → ℂ) (c : ℂ) :=
  Tendsto v (𝓝[{z : ℂ | z.im ≠ 0}] 0) (𝓝 c)

def extend (v : ℂ → ℂ) (c : ℂ) (z : ℂ) := if z.im = 0 then c else v z

lemma lateral.continuous (h : lateral v c) : ContinuousAt (extend v c) 0 := by
  rw [ContinuousAt,show extend v c 0 = c by simp [extend]]
  intro s hs
  have hu : ∀ᶠ z in 𝓝 (0:ℂ), z.im ≠ 0 → v z ∈ s :=
    eventually_nhdsWithin_iff.mp (show ∀ᶠ z in 𝓝[{w : ℂ | w.im ≠ 0}] 0, v z ∈ s from h hs)
  change ∀ᶠ z in 𝓝 (0:ℂ), extend v c z ∈ s
  filter_upwards [hu] with z hz
  rw [extend]
  split_ifs with h₁
  · exact mem_of_mem_nhds hs
  exact hz h₁

def axisTime (t : ℝ) := (t : ℂ) * Complex.I

lemma axis_im (t : ℝ) : (axisTime t).im = t := by simp [axisTime]

lemma axis_cont : Continuous axisTime := Complex.continuous_ofReal.mul continuous_const

def verticalFlux (g d : ℂ → ℂ) (θ : ℝ → ℝ) (t : ℝ) :=
  (↑(deriv θ t) : ℂ) * g (axisTime t) + (θ t : ℂ) * (d (axisTime t) * Complex.I)

lemma outside (g d : ℂ → ℂ) {t : ℝ} (ht : t ∉ tsupport θ) :
    verticalFlux g d θ =ᶠ[𝓝 t] fun _ => 0 := by
  have he : θ =ᶠ[𝓝 t] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp ht
  filter_upwards [he,he.deriv] with s hs hd
  simp [verticalFlux,hs,hd]

lemma OnStrip.vertical_cont (h : OnStrip g v Q R) (hl : lateral v c)
    (hs : ContDiff ℝ ∞ θ) (ho : θ =ᶠ[𝓝 0] fun _ => 1) (ht : tsupport θ ⊆ Ioo (-R) R) :
    Continuous (verticalFlux g (extend v c) θ) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases hx : t ∈ tsupport θ
  · by_cases h0 : t = 0
    · subst t
      have he : ContinuousAt (fun s => extend v c (axisTime s)) 0 :=
        (show ContinuousAt (extend v c) (axisTime 0) by simpa [axisTime] using! hl.continuous).comp
          (f := axisTime) (axis_cont.continuousAt (x := 0))
      apply (he.mul (continuousAt_const (y := Complex.I))).congr
      filter_upwards [ho,ho.deriv] with s hw hd
      simp [verticalFlux,hw,hd]
    · have hn : (axisTime t).im ≠ 0 := by rwa [axis_im]
      have hr : |(axisTime t).im| ≤ R := by rw [axis_im]; exact (abs_lt.mpr (ht hx)).le
      have hg := (h.2.1 _ hn hr).continuousAt.comp (f := axisTime) axis_cont.continuousAt
      have hv : ContinuousAt (fun s => extend v c (axisTime s)) t := by
        apply ((h.2.2.1 _ hn hr).comp (f := axisTime) axis_cont.continuousAt).congr
        filter_upwards [eventually_ne_nhds h0] with s hne
        simp [extend,axis_im,hne]
      exact ((Complex.continuous_ofReal.comp (hs.continuous_deriv (by simp))).continuousAt.mul hg).add
        ((Complex.continuous_ofReal.comp hs.continuous).continuousAt.mul
          (hv.mul (continuousAt_const (y := Complex.I))))
  · exact continuousAt_const.congr (outside g (extend v c) hx).symm

end SpinGap.Pilot.ChargeBoundary
