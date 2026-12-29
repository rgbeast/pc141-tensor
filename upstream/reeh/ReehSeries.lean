module

public import ReehBaire
public import TensorWightman.ReehSchlieder

@[expose] public section

/-! An explicit positive multiplier sequence turning an arbitrary
series of test functions into a convergent series in Schwartz space. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Reeh

export TensorWightman.QFT.Reeh (box factor factor_pos term term_le cap_sum series)

open Profile Last Last.Bochner
open Reconstruction Cluster ChargeBoundary
open Corr (SpaceTest)
variable {f g : SpaceTest} {U : Set H4} {r : ℝ}
open Tests

theorem term_summable (g : ℕ → SpaceTest) : Summable (term g) :=
  TensorWightman.QFT.Reeh.term_summable g

lemma series_apply (D : SpaceTest →L[ℂ] ℂ) (g : ℕ → SpaceTest) :
    D (series g) = ∑' n, (factor g n : ℂ) * D (g n) :=
  TensorWightman.QFT.Reeh.series_apply D g

export TensorWightman.QFT.Reeh (series_positive series_real series_nonneg)
end SpinGap.Pilot.Reeh
