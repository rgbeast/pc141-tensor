module

public import PilotGenerator
public import PilotSpinProbe
public import Theorem1
public import TensorWightman.Translation

@[expose] public section

/-! Application to the published mass-gap criterion. The null-shell
condition is explicit here and is proved in PilotNullResult.
The Hamiltonian, measure, and threshold in the conclusion are those
of the input representation. -/
open MeasureTheory Set Filter Topology
open scoped Real InnerProductSpace ENNReal
noncomputable section
namespace SpinGap.Pilot
open Profile Diagonal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

export TensorWightman.QFT (Spectral)

namespace Spectral
export TensorWightman.QFT.Spectral (mk)
end Spectral

structure StressInput (s : Spectral E) where
  D : Source.Stress E
  laws : Source.Laws s.A D
  light : Source.NullRelation s.P D

namespace StressInput
variable {s : Spectral E} (d : StressInput s)

def R := Source.resolution s.P.cyclic.some s.coefficients s.positive d.laws d.light
theorem diagonal : Diagonalizes s.A d.R :=
  Source.diagonal s.P.cyclic.some s.coefficients s.positive d.laws d.light
theorem original (v : E) : joint d.R v = s.P.μ v :=
  Source.original s.P.cyclic.some s.coefficients s.positive d.laws d.light v
theorem threshold {B : Set ℝ} (hB : MeasurableSet B) :
    d.R.σ₂ B = 0 ↔ Source.Absent s.P d.D B :=
  Source.spin_test s.P.cyclic.some s.coefficients s.positive d.laws d.light hB

theorem projection (b : ℝ) :
    d.R.projections.cut b = s.P.P (Prod.fst ⁻¹' Ioo 0 b) := by
  let F := s.P.cyclic.some
  ext u
  apply d.R.unique
  filter_upwards [d.R.projections.apply b u,
    F.projection (measurable_fst measurableSet_Ioo) u] with x hx hy
  rw [hx]
  change (if (F.momentum x).1 ∈ Ioo 0 b then F.ψ u x else 0) =
    F.ψ (s.P.P (Prod.fst ⁻¹' Ioo 0 b) u) x
  rw [hy]
  by_cases h : (F.momentum x).1 ∈ Ioo 0 b
  · erw [ite_eq_left h,Set.indicator_of_mem (show x ∈ F.momentum ⁻¹' Prod.fst ⁻¹' Ioo 0 b from h)]
  · erw [ite_eq_right h,Set.indicator_of_notMem (show x ∉ F.momentum ⁻¹' Prod.fst ⁻¹' Ioo 0 b from h)]

theorem generates : Generator.Generates s.A d.R.H := Generator.graph d.diagonal

include d in
theorem hamiltonian : ∃! H : E →ₗ.[ℂ] E, Generator.Generates s.A H := by
  exact ⟨d.R.H,d.generates,fun _ hh => Generator.unique hh d.generates⟩

theorem covariance : d.R.LawCovariance :=
  lawCovariance s.A _ (represents_of_diagonal _ _ d.diagonal)
theorem vacuum : d.R.SimpleVacuum s.o :=
  simple s.A _ (represents_of_diagonal _ _ d.diagonal) _ s.invariant s.unique

/-- This intermediate interface is reduced in PilotOrdered. The field
family is constructed there. Multi-field insertions remain an input. -/
structure Remaining where
  κ : ℂ
  nonzero : κ ≠ 0
  fields : Cone.Family E
  patch : ∀ i, Tube.Patch (fields.length i)
  words : ∀ i, ∀ φ : Tube.Smear (fields.length i), tsupport φ.f ⊆ (patch i).U →
    Nonempty (SampledWord d.R s.o κ (Cone.smeared (fields.fields i) φ))

def theory (w : d.Remaining) : Theory d.R :=
  (MomentumData.of_patches s.o d.vacuum d.covariance w.κ w.nonzero w.fields w.patch w.words).theory

theorem vacuum_eq (w : d.Remaining) : (d.theory w).vacuum = s.o := rfl

theorem original_gap (w : d.Remaining) {H : E →ₗ.[ℂ] E} (hh : Generator.Generates s.A H)
    {D : ℝ} (hD : 0 < D) (ht : Source.Absent s.P d.D (Ioo 0 D)) :
    IsSelfAdjoint H ∧ H.IsClosed ∧ Dense (H.domain : Set E) ∧
    s.P.P (Prod.fst ⁻¹' Ioo 0 (D/2)) = 0 ∧
    (∀ z ∈ reducedSpectrum H s.o, z.im = 0 ∧ D/2 ≤ z.re) := by
  have : Nontrivial E := ⟨s.o.Ω,0,by
    intro hz
    have he := s.o.normalized
    simp [hz] at he⟩
  have hσ := (d.threshold measurableSet_Ioo).mpr ht
  rw [← Generator.identify d.diagonal hh,← d.projection]
  obtain ⟨ha,hc,hd,_,_,hs,_⟩ := (d.theory w).operator_gap hD hσ
  exact ⟨ha,hc,hd,((d.theory w).mass_gap hD hσ).2.1,hs⟩

end StressInput
end SpinGap.Pilot
