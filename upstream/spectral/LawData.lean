module

public import LawJoint
public import TensorWightman.SpectralMeasure

@[expose] public section

/-! Forward support and the vacuum atom need only be checked on a
dense family. The projection at zero is determined by those tests. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v : E} {S T : Set H4}

export TensorWightman.QFT.Last (future_closed)

namespace ScalarLaws
variable (a : ScalarLaws M) {D : Set E} {o : Vacuum.State E}

lemma supported (hd : Dense D) (hs : ∀ v ∈ D, a.μ v futureSetᶜ = 0) :
    a.P futureSetᶜ = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  have hc : IsClosed {v : E | a.P futureSetᶜ v = 0} :=
    isClosed_eq (a.P _).continuous continuous_const
  apply closure_minimal _ hc (hd u)
  intro v hv
  change a.P futureSetᶜ v = 0
  have he := a.mass future_closed.measurableSet.compl v
  simp only [hs v hv,ENNReal.toReal_zero] at he
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp he)

lemma vacuum_mass (hd : Dense D)
    (ha : ∀ v ∈ D, (a.μ v {0}).toReal = ‖⟪o.Ω,v⟫_ℂ‖ ^ 2) (u : E) :
    (a.μ u {0}).toReal = ‖⟪o.Ω,u⟫_ℂ‖ ^ 2 := by
  have hm := measurableSet_singleton (0:H4)
  rw [← a.mass hm]
  have hc : IsClosed {v : E | ‖a.P {0} v‖ ^ 2 = ‖⟪o.Ω,v⟫_ℂ‖ ^ 2} :=
    isClosed_eq ((a.P _).continuous.norm.pow _) ((continuous_const.inner continuous_id).norm.pow _)
  exact closure_minimal (fun v hv => (a.mass hm v).trans (ha v hv)) hc (hd u)

lemma unique_vacuum (hd : Dense D) (hi : ∀ x, M.shift x o.Ω = o.Ω)
    (ha : ∀ v ∈ D, (a.μ v {0}).toReal = ‖⟪o.Ω,v⟫_ℂ‖ ^ 2) (u : E)
    (hu : ∀ x, M.shift x u = u) : ∃ c : ℂ, c • o.Ω = u := by
  have hq (x : H4) : M.shift x (o.Q u) = o.Q u := by
    change M.shift x (u - o.P u) = u - o.P u
    rw [map_sub,hu,o.project,_root_.map_smul,hi]
  have he := a.vacuum_mass hd ha (o.Q u)
  rw [(a.law _).atom hq,← a.mass MeasurableSet.univ,a.P_apply MeasurableSet.univ,
    (a.law _).cut_univ,o.orthogonal,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at he
  exact ⟨_,(sub_eq_zero.mp (show u - ⟪o.Ω,u⟫_ℂ • o.Ω = 0 from
    norm_eq_zero.mp (sq_eq_zero_iff.mp he))).symm⟩

def data (o : Vacuum.State E) (hd : Dense D)
    (hi : ∀ x, M.shift x o.Ω = o.Ω) (hs : ∀ v ∈ D, a.μ v futureSetᶜ = 0)
    (ha : ∀ v ∈ D, (a.μ v {0}).toReal = ‖⟪o.Ω,v⟫_ℂ‖ ^ 2) : Data E where
  M := M
  J := a.joint
  o := o
  spectralRepresentation := a.law
  positiveEnergy := a.supported hd hs
  uniqueVacuum := a.unique_vacuum hd hi ha
  vacuumInvariant := hi

/-- Every compatible joint resolution has the same Borel projections. -/
theorem canonical (J : Joint E) (h : ∀ v, Law M v (J.diagonal v))
    (hS : MeasurableSet S) : J.projection S = a.P S :=
  TensorWightman.QFT.Last.ScalarLaws.canonical a J h hS

end ScalarLaws

end SpinGap.Pilot.Last
