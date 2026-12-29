module

public import ChargeTime
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-! The holomorphic derivative of a compact spatial smearing of a
Fourier-Laplace transform. The remaining real spatial variables enter
only in a continuous family of affine intercepts. -/
open MeasureTheory Set Filter Topology Function Metric
open scoped Real InnerProductSpace
noncomputable section
namespace SpinGap.Pilot.ChargeBoundary
open Profile Tube Residual
variable {n : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
  {S : Set P} {L : Space3 → Form P} {K : Form P} {z : ℂ}

def average (S : Set P) (W : Joint.Functional P) (b : Space3 → ℝ)
    (L : Space3 → Form P) (K : Form P) (z : ℂ) :=
  ∫ x, b x • W (packet S (line (L x) K z))

omit [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] in
lemma line_continuous (h : Continuous L) (K : Form P) :
    Continuous (fun p : ℂ × Space3 => line (L p.2) K p.1) :=
  (h.comp continuous_snd).add (continuous_fst.smul continuous_const)

lemma line_section (h : Continuous L) (W : Joint.Functional P)
    (hz : ∀ x, line (L x) K z ∈ Residual.interior S) :
    Continuous (fun x => W (packet S (line (L x) K z))) :=
  continuous_iff_continuousAt.mpr (fun x => W.continuous.continuousAt.comp
    ((packet_cont (hz x)).comp (f := fun y => line (L y) K z)
      (h.continuousAt.add continuousAt_const)))

theorem average_deriv (W : Joint.Functional P) {b : Space3 → ℝ}
    (hb : Continuous b) (hk : HasCompactSupport b) (h : Continuous L)
    (hz : ∀ᶠ w in 𝓝 z, ∀ x, line (L x) K w ∈ Residual.interior S) :
    HasDerivAt (average S W b L K) (average S (Joint.partialD K W) b L K z) z := by
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hz
  let V := Joint.partialD K W
  let G (w : ℂ) (x : Space3) := W (packet S (line (L x) K w))
  let D (w : ℂ) (x : Space3) := V (packet S (line (L x) K w))
  have hD : ContinuousOn (uncurry D) (closedBall z r ×ˢ tsupport b) := by
    intro p hp
    have hi := hsub hp.1 p.2
    exact (V.continuous.continuousAt.comp
      ((packet_cont hi).comp (f := fun q : ℂ × Space3 => line (L q.2) K q.1)
        (line_continuous h K).continuousAt)).continuousWithinAt
  obtain ⟨M,hM⟩ := ((isCompact_closedBall z r).prod hk).exists_bound_of_continuousOn hD
  have hc (w : ℂ) (hw : ∀ x, line (L x) K w ∈ Residual.interior S) :
      Continuous (fun x => (b x : ℂ) * G w x) :=
    (Complex.continuous_ofReal.comp hb).mul (line_section h W hw)
  have hd : Continuous (fun x => (b x : ℂ) * D z x) :=
    (Complex.continuous_ofReal.comp hb).mul (line_section h V hz.self_of_nhds)
  have hh : ∀ᵐ x ∂volume, ∀ w ∈ ball z r,
      ‖(b x : ℂ) * D w x‖ ≤ ‖b x‖ * M := by
    filter_upwards with x w hw
    rw [norm_mul,Complex.norm_real]
    by_cases hx : b x = 0
    · simp [hx]
    exact mul_le_mul_of_nonneg_left (hM (w,x) ⟨ball_subset_closedBall hw,subset_tsupport b hx⟩)
      (norm_nonneg _)
  have he : ∀ᵐ x ∂volume, ∀ w ∈ ball z r,
      HasDerivAt (fun u => (b x : ℂ) * G u x) ((b x : ℂ) * D w x) w := by
    filter_upwards with x w hw
    have hi : w ∈ Residual.domain S (L x) K := hsub (ball_subset_closedBall hw) x
    have ht := (line_analytic W _ hi).differentiableAt.hasDerivAt
    rw [Joint.line_deriv W hi] at ht
    exact ht.const_mul _
  have hcomp : HasCompactSupport (fun x => (b x : ℂ) * G z x) :=
    (hk.comp_left Complex.ofReal_zero).mul_right
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w x => (b x : ℂ) * G w x) (F' := fun w x => (b x : ℂ) * D w x)
    (bound := fun x => ‖b x‖ * M) (Metric.ball_mem_nhds z hr) (hz.mono (fun w hw => (hc w hw).aestronglyMeasurable))
    ((hc z hz.self_of_nhds).integrable_of_hasCompactSupport hcomp)
    hd.aestronglyMeasurable hh ((hb.integrable_of_hasCompactSupport hk).norm.mul_const M) he).2
  simpa only [average,Complex.real_smul,G,D,V] using! hmain

end SpinGap.Pilot.ChargeBoundary
