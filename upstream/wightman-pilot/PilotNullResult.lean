module

public import PilotNullIntegral

@[expose] public section

/-! The massless restriction is a theorem. No mass-shell density,
disintegration, finite multiplicity hypothesis or supplementary
little-group postulate is needed. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Null
open Profile
open Flux (Ix)
open Modulation (Test)
open Fields (Index Args)
open Source (light light_meas)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {s : Spectral E} {I Tag : Type} {r : Tag → ℕ}
open Stress (System rank label)
open Lie (J K coord dir axis flow)
variable (O : System s)

variable (h : O.Tensorial) (hs : Stress.symmetric O) (hc : Stress.conserved O)

include h hs hc in
theorem amplitude (a b : Ix) :
    ∀ᵐ x ∂μ s, ((↑((F s).momentum x).1 : ℂ)^2 * A O x a b) =
      (↑(KL.lower ((F s).momentum x) a) * ↑(KL.lower ((F s).momentum x) b)) * A O x 0 0 := by
  filter_upwards [Lie.longitudinal (F s).measurable (local_finite O) (covariant O h)
    (future s) (null s) (transverse O hs hc) (U a) (U b)] with x hx
  rw [mink_U,mink_U,t_U,t_e,Complex.real_smul,Complex.real_smul,
    Complex.ofReal_mul,Complex.ofReal_pow] at hx
  exact hx

include h hs hc in
theorem relation : Source.NullRelation s.P (Stress.D O) := by
  intro a b
  let f := Source.times 0 (Source.times 0 heat)
  let g := Source.times a (Source.times b heat)
  let v := Stress.D O a b f
  let w := Stress.D O 0 0 g
  have ha := (ae_restrict_iff' (measurable s)).mp (amplitude O h hs hc a b)
  have hl := Stress.laws O hs hc
  apply (F s).inject
  filter_upwards [(F s).projection light_meas v,(F s).projection light_meas w,
    (F s).value s.coefficients s.positive (hl.translates a b) f,
    (F s).value s.coefficients s.positive (hl.translates 0 0) g,ha] with x hv hw hf hg he
  change (F s).ψ (s.P.P light v) x = (F s).ψ (s.P.P light w) x
  rw [hv,hw]
  by_cases hx : x ∈ (F s).momentum ⁻¹' light
  · rw [indicator_of_mem hx,indicator_of_mem hx]
    change (F s).ψ (Stress.D O a b f) x = (F s).ψ (Stress.D O 0 0 g) x
    rw [hf,hg]
    change f ((F s).momentum x) * A O x a b = g ((F s).momentum x) * A O x 0 0
    simp only [f,g,Source.times_apply,show ∀ p, KL.lower p 0 = p.1 from fun _ => rfl]
    linear_combination heat ((F s).momentum x) * (he hx)
  · rw [indicator_of_notMem hx,indicator_of_notMem hx]

end SpinGap.Pilot.Null

namespace SpinGap.Pilot.Stress
open Profile Flux Diagonal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {s : Spectral E} (O : System s)
    (h : O.Tensorial) (hs : symmetric O) (hc : conserved O)

def fromOperators : StressInput s := source O hs hc (Null.relation O h hs hc)

include h hs hc in
theorem spectral_and_pair :
    ∃ R : Resolution E, Diagonalizes s.A R ∧ (∀ v, joint R v = s.P.μ v) ∧
      R.LawCovariance ∧ R.SimpleVacuum s.o ∧
      (∀ H, Generator.Generates s.A H ↔ H = R.H) ∧
      (∀ b, R.projections.cut b = s.P.P (Prod.fst ⁻¹' Ioo 0 b)) ∧
      (∀ B, MeasurableSet B → (R.σ₂ B = 0 ↔ Source.Absent s.P (D O) B)) ∧
      ∀ a b i j (f : Tube.RawTest 1),
        kernel O (label a b) (label i j) f =
          ∫ x, f (Corr.down (R.momentum x)) * ⟪R.t x a b,R.t x i j⟫_ℂ ∂R.μ := by
  let a := fromOperators O h hs hc
  refine ⟨a.R,a.diagonal,a.original,a.covariance,a.vacuum,fun H => ?_,a.projection,
    fun _ hB => a.threshold hB,common O hs hc (Null.relation O h hs hc)⟩
  exact ⟨fun hg => (Generator.identify a.diagonal hg).symm,fun e => e.symm ▸ a.generates⟩

/-- The remaining hypotheses are specifically the multi-insertion
input, not a spectral representation or a massless restriction. -/
theorem conditional_gap (w : (fromOperators O h hs hc).Remaining)
    {H : E →ₗ.[ℂ] E} (hh : Generator.Generates s.A H) {d : ℝ} (hd : 0 < d)
    (ht : Source.Absent s.P (D O) (Ioo 0 d)) :
    IsSelfAdjoint H ∧ H.IsClosed ∧ Dense (H.domain : Set E) ∧
    s.P.P (Prod.fst ⁻¹' Ioo 0 (d/2)) = 0 ∧
    (∀ z ∈ reducedSpectrum H s.o, z.im = 0 ∧ d/2 ≤ z.re) :=
  (fromOperators O h hs hc).original_gap w hh hd ht

end SpinGap.Pilot.Stress
