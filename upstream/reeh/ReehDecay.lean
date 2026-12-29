module

public import ReehPeak
public import TensorWightman.LocalSpectrum

@[expose] public section

/-! A polynomial weight for passing from Hilbert norm approximation to
uniform approximation of scalar coefficients on a complete line. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Reeh

export TensorWightman.QFT.Reeh (weight weight_size weight_lower weight_ne reduce weight_power)

open Profile Last Last.Bochner
open Complex (I)

variable {f : ℂ → ℂ} {C : ℝ}

lemma reduce_small (hb : ∀ z ∈ closed, ‖f z‖ ≤ C) (N : ℕ) : Small (reduce N f) :=
  TensorWightman.QFT.Reeh.reduce_small hb N

export TensorWightman.QFT.Reeh (Boundary)

namespace Boundary
export TensorWightman.QFT.Reeh.Boundary (add)

export TensorWightman.QFT.Reeh.Boundary (mul)
end Boundary

export TensorWightman.QFT.Reeh (boundary_zero)
end SpinGap.Pilot.Reeh
