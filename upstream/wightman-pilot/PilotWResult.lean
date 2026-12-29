module

public import PilotWightman
public import TensorWightman.Fields

@[expose] public section

/-! Statements in the coordinates and operators of the time-last system.
The final two theorems identify separately the residual many-field
assumption. The pair criteria require none of it. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Wightman
open Profile
open Last (pos mom Data)
open Corr (SpaceTest)
open Flux (Ix)
open Null (U entry)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {s : Spectral E} {d : Data E} {L : Type} [AddCommGroup L] [Module ℂ L]

open Diagonal
variable {W : System d L}

export TensorWightman.QFT.Wightman (Generates)

namespace StressTensor
variable (A : StressTensor W)

def input : StressInput d.spectral :=
  Stress.fromOperators A.operators A.tensorial A.symmetric A.conserved

def spin := Full.sigma A.operators
def shear := Full.shear A.operators
def signal := Curl.spatial A.operators
def S := Stress.block (Stress.kernel A.operators)
def window (r : ℝ) := {q : Four | 0 < Polarization.mass2 (KL.lower q) ∧
    Polarization.mass2 (KL.lower q) < r^2}

/-- Conditional only on the supplied Wightman and stress data. -/
theorem law : KL.Law A.input.R (Full.rho A.operators) A.spin :=
  Full.law A.operators A.tensorial A.symmetric A.conserved
theorem invariant (b : Space3) : A.spin.map (boost b) = A.spin :=
  Full.invariant A.operators A.tensorial A.symmetric A.conserved b

theorem criterion {D : ℝ} (hD : 0 < D) :
    Exponential A.signal D ↔ A.spin (window D) = 0 :=
  Curl.criterion A.operators A.tensorial A.symmetric A.conserved hD

theorem projection {D : ℝ} (hD : 0 < D) :
    Exponential A.signal D ↔ d.J.projection (mom ⁻¹' window D) A.shear = 0 :=
  Curl.projections A.operators A.tensorial A.symmetric A.conserved hD

theorem log_rate (hn : A.shear ≠ 0) :
    Tendsto (fun r => -Real.log (A.signal r) / r) atTop (𝓝 A.input.R.spinEdge) :=
  Curl.rate A.operators A.tensorial A.symmetric A.conserved hn

include A in
theorem generator : ∃! H : E →ₗ.[ℂ] E, Generates d H := A.input.hamiltonian

theorem support : massSupport (A.spin.map KL.mass) = massSupport A.input.R.σ₂ := by
  ext q
  simp only [massSupport,mem_ofPred_eq]
  refine forall_congr' fun r => forall_congr' fun _ => ?_
  rw [Measure.map_apply KL.mass_continuous.measurable measurableSet_Ioo]
  exact not_congr (A.law.mass_zero measurableSet_Ioo).symm

theorem single {B : Set Four} (hB : MeasurableSet B) :
    A.spin B = 0 ↔ d.J.projection (mom ⁻¹' B) A.shear = 0 :=
  Full.single A.operators A.tensorial A.symmetric A.conserved hB

theorem gap (w : A.input.Remaining) {H : E →ₗ.[ℂ] E} (hh : Generates d H)
    {D : ℝ} (hD : 0 < D) (ht : A.spin (window D) = 0) :
    IsSelfAdjoint H ∧ H.IsClosed ∧ Dense (H.domain : Set E) ∧
    d.J.projection {p | p 3 ∈ Ioo 0 (D/2)} = 0 ∧
    (∀ z ∈ reducedSpectrum H d.o, z.im = 0 ∧ D/2 ≤ z.re) :=
  Full.gap A.operators A.tensorial A.symmetric A.conserved w hh hD ht

theorem two_sided (w : A.input.Remaining) {H : E →ₗ.[ℂ] E} (hh : Generates d H)
    {u : E} (hu : ⟪d.o.Ω,u⟫_ℂ = 0) (hn : u ≠ 0) :
    ∃ m Δ : ℝ, IsLeast (Complex.re '' reducedSpectrum H d.o) m ∧
      reducedSpectrum H d.o = {z | z.im = 0 ∧ m ≤ z.re} ∧
      IsLeast (massSupport (A.spin.map KL.mass)) Δ ∧ m ≤ Δ ∧ Δ ≤ 2*m ∧
      (0 < m ↔ 0 < Δ) ∧ A.shear ≠ 0 ∧
      Tendsto (fun r => -Real.log (A.signal r) / r) atTop (𝓝 Δ) := by
  have : Nontrivial E := ⟨u,0,hn⟩
  let T := A.input.theory w
  have he : A.input.R.states.Nonempty := Resolution.excited A.input.vacuum.unique hu hn
  obtain ⟨hs,hΔ,hlo,hhi,hiff⟩ := T.two_sided he
  have hv : A.shear ≠ 0 := by
    intro h
    have hz := (A.single (B := Set.univ) MeasurableSet.univ).mpr (by rw [h,map_zero])
    apply hs
    apply Measure.measure_univ_eq_zero.mp
    rw [A.law.mass_zero MeasurableSet.univ,preimage_univ]
    exact hz
  rw [← Generator.identify A.input.diagonal hh,A.support]
  exact ⟨_,_,(T.hamiltonian_bottom he).2,(T.full_spectra he zero_lt_one).1,hΔ,
    hlo,hhi,hiff,hv,A.log_rate hv⟩

end StressTensor
end SpinGap.Pilot.Wightman
