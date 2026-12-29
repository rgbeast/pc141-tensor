module

public import ReehVector
public import PilotBilinear
public import TensorWightman.LocalSpectrum

@[expose] public section

/-! Uniform polynomial control of a moving Schwartz input by Baire.
Only separate continuity and finite seminorm bounds are used. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Reeh

export TensorWightman.QFT.Reeh (one_pow modulated modulated_cap)

open Profile Last Last.Bochner
open Reconstruction Tests Modulation Residual
open Corr (SpaceTest)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {A : H4 → SpaceTest →L[ℂ] E}

lemma local_growth (h : ∀ g, Growth (fun x => A x g)) :
    ∃ n : ℕ, ∀ᶠ g in 𝓝 (0 : SpaceTest), ∀ x,
      ‖A x g‖ ≤ (2*n+1) * (1+‖x‖)^n :=
  TensorWightman.QFT.Reeh.local_growth h

export TensorWightman.QFT.Reeh (moving)

theorem moving_test (h : ∀ g, Growth (fun x => A x g)) (f : SpaceTest) :
    Growth (fun x => A x (shiftTest x f)) :=
  TensorWightman.QFT.Reeh.moving_test h f

end SpinGap.Pilot.Reeh
