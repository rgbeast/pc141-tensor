module

public import PilotInvariant

@[expose] public section

/-! A single operator vector detects exactly the spin-two threshold.
The heat damping is one unit of Euclidean time on each leg. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Full
open Null Profile Diagonal
open Stress (System rank label D)
open Source (times)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {s : Spectral E} (O : System s)
    (h : O.Tensorial) (hs : Stress.symmetric O) (hc : Stress.conserved O)

def shear := D O 1 2 (times 0 Pilot.heat) - D O 0 2 (times 1 Pilot.heat)

lemma shear_value :
    ∀ᵐ x ∂(F s).measure, (F s).ψ (shear O) x =
      Real.exp (-((F s).momentum x).1) •
        Polarization.curl (KL.lower ((F s).momentum x)) (A O x) 0 1 2 := by
  filter_upwards [(F s).sub (D O 1 2 (times 0 Pilot.heat)) (D O 0 2 (times 1 Pilot.heat)),
    (F s).value s.coefficients s.positive (O.momentum_cov (label 1 2)) (times 0 Pilot.heat),
    (F s).value s.coefficients s.positive (O.momentum_cov (label 0 2)) (times 1 Pilot.heat),
    (F s).supported closed_cone.measurableSet s.positive] with x he hu hv hp
  rw [shear,he,D,D,hu,hv,Source.times_apply,Source.times_apply,Pilot.heat_value hp]
  change (↑(Real.exp _) * ↑(KL.lower _ 0)) * A O x 1 2 -
    (↑(Real.exp _) * ↑(KL.lower _ 1)) * A O x 0 2 = _
  norm_num [Polarization.curl,Polarization.metric,Complex.real_smul,
    show (1 : Flux.Ix) ≠ 2 by decide,show (0 : Flux.Ix) ≠ 2 by decide]
  ring

theorem damped : KL.Damped (Stress.fromOperators O h hs hc).R 1 (shear O) := by
  refine ⟨zero_lt_one,?_⟩
  simp only [one_mul]
  exact shear_value O

include h hs hc in
theorem single {S : Set Four} (hS : MeasurableSet S) :
    sigma O S = 0 ↔ s.P.P S (shear O) = 0 := by
  have ht := (law O h hs hc).signal_zero hS
  rw [momentum O h hs hc] at ht
  rw [ht]
  have hh := (F s).projection hS (shear O)
  change (∀ᵐ x ∂(F s).measure, (F s).momentum x ∈ S →
    Polarization.curl (KL.lower ((F s).momentum x)) (A O x) 0 1 2 = 0) ↔ _
  constructor
  · intro hv
    apply (F s).inject
    filter_upwards [hh,shear_value O,(F s).psi_zero,hv] with x h₁ h₂ hz hx
    rw [h₁,hz]
    by_cases ht : x ∈ (F s).momentum ⁻¹' S
    · rw [indicator_of_mem ht,h₂,hx ht,smul_zero]
    · rw [indicator_of_notMem ht]
  · intro hz
    rw [hz] at hh
    filter_upwards [hh,shear_value O,(F s).psi_zero] with x h₁ h₂ h₃
    intro hx
    rw [h₃,indicator_of_mem (show x ∈ (F s).momentum ⁻¹' S from hx),h₂] at h₁
    exact (smul_eq_zero.mp h₁.symm).resolve_left (Real.exp_pos _).ne'

theorem exact_rate {d : ℝ} (hd : 0 ≤ d) :
    Exponential ((Stress.fromOperators O h hs hc).R.correlator (shear O)) d ↔
      Source.Absent s.P (D O) (Ioo 0 d) := by
  let a := Stress.fromOperators O h hs hc
  exact (Resolution.exponential_high (A := a.R) (a.R.momentum_meas 0) _ d).trans
    (((law O h hs hc).threshold (spin_covariant O h hs hc) (damped O h hs hc) hd).trans
      ((a.R.spin_threshold hd).symm.trans (a.threshold measurableSet_Ioo)))

omit [CompleteSpace E] in
/-- Sharpness needs only a nonzero shear vector. This statement is
independent of cyclic multi-point data and of the Ward normalization. -/
lemma bounded {R : Resolution E} {u : E} (hu : u ≠ 0)
    (h : ∀ d, d ∈ R.thresholds → R.High d u) : BddAbove R.thresholds := by
  by_contra hb
  have hs : ∀ n : ℕ, R.High n u := by
    intro n
    obtain ⟨d,hd,hn⟩ := not_bddAbove_iff.mp hb n
    filter_upwards [h d hd] with x hx he
    exact hx (he.trans hn)
  have hz : ∀ᵐ x ∂R.μ, R.ψ u x = 0 := by
    have hh : ∀ᵐ x ∂R.μ, ∀ n : ℕ, R.p x 0 < n → R.ψ u x = 0 := ae_all_iff.mpr hs
    filter_upwards [hh] with x hx
    obtain ⟨n,hn⟩ := exists_nat_gt (R.p x 0)
    exact hx n hn
  apply hu
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [← R.norm]
  apply integral_eq_zero_of_ae
  filter_upwards [hz] with x hx
  simp [hx]

theorem sharp (hne : shear O ≠ 0) :
    let R := (Stress.fromOperators O h hs hc).R
    Sharp (R.correlator (shear O)) R.spinEdge := by
  let R := (Stress.fromOperators O h hs hc).R
  have ht (d : ℝ) (hd : 0 ≤ d) : R.High d (shear O) ↔ R.Threshold d :=
    (law O h hs hc).threshold (spin_covariant O h hs hc) (damped O h hs hc) hd
  have hb : BddAbove R.thresholds :=
    bounded hne (fun d hd => (ht d hd.1).mpr hd.2)
  have hn : 0 ≤ R.spinEdge := R.thresholds_nonempty.choose_spec.1.trans
    (le_csSup hb R.thresholds_nonempty.choose_spec)
  apply Resolution.sharp (A := R) (R.momentum_meas 0)
    ((ht _ hn).mpr (R.threshold_sup hb))
  intro d hd hh
  have hd' := hn.trans hd.le
  exact not_le_of_gt hd (le_csSup hb ⟨hd',(ht d hd').mp hh⟩)

end SpinGap.Pilot.Full
