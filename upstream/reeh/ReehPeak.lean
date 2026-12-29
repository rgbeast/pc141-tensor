module

public import ReehHalf
public import TensorWightman.LocalSpectrum

@[expose] public section

/-! A bounded holomorphic weight below one on both real tails,
strictly larger than one at any prescribed point in the open half-plane. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Reeh

export TensorWightman.QFT.Reeh (kernel kernel_im kernel_ne kernel_bound norm_exp peak peak_bound)

open Profile Last Last.Bochner
open Complex (I)
variable {r d : ℝ} {z : ℂ}

export TensorWightman.QFT.Reeh (peak_hol)

lemma peak_outside (hr : 0 < r) (hd : 0 < d) (t : ℝ) (ht : r ≤ |t|) :
    ‖peak r d t‖ ≤ 1 :=
  TensorWightman.QFT.Reeh.peak_outside hr hd t ht

lemma peak_inside (r : ℝ) (hz : z ∈ upper) : ∃ d : ℝ, 0 < d ∧ 1 < ‖peak r d z‖ :=
  TensorWightman.QFT.Reeh.peak_inside r hz

end SpinGap.Pilot.Reeh
