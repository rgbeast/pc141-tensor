module

public import ReehResponse
public import ReehSeries
public import TensorWightman.ReehSchlieder

@[expose] public section

/-! Convolution squares of real even bumps have nonnegative
responses. At each fixed momentum the responses tend to one. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Reeh

export TensorWightman.QFT.Reeh (piece convolution_value piece_real piece_support)

open Profile Last Last.Bochner
open Reconstruction Cluster ChargeBoundary
open Corr (SpaceTest)
variable {f g : SpaceTest} {U : Set H4} {r : ℝ}
open Metric

private lemma response_piece (n : ℕ) (p : H4) :
    response p (piece n) =
      response p (TensorWightman.QFT.ChargeBoundary.center n) *
      response p (TensorWightman.QFT.ChargeBoundary.center n) :=
  response_convolution p _ _

lemma piece_wave (n : ℕ) (p : H4) :
    (response p (piece n)).im = 0 ∧ 0 ≤ (response p (piece n)).re :=
  TensorWightman.QFT.Reeh.piece_wave n p

export TensorWightman.QFT.Reeh (piece_limit)
end SpinGap.Pilot.Reeh
