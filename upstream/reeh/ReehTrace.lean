module

public import ReehPeak
public import TensorWightman.LocalSpectrum

@[expose] public section

/-! Boundary uniqueness stable under uniform approximation on the
real axis. Powers of a bounded holomorphic weight replace an assumption
of analytic continuation across the interval. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Reeh

namespace Small
export TensorWightman.QFT.Reeh.Small (weight)
end Small

open Profile Last Last.Bochner
variable {f g : ℂ → ℂ} {C r d : ℝ} {u : ℝ → ℂ}

export TensorWightman.QFT.Reeh (gain)

abbrev Approximable (u : ℝ → ℂ) :=
  TensorWightman.QFT.Reeh.Approximable u

export TensorWightman.QFT.Reeh (interior_small)

theorem Approximable.unique (ha : Approximable u) (hc : 0 < C)
    (hb : ∀ x, ‖u x‖ ≤ C) (hr : 0 < r) (hu : ∀ x, |x| < r → u x = 0) (x : ℝ) :
    u x = 0 :=
  TensorWightman.QFT.Reeh.Approximable.unique ha hc hb hr hu x

end SpinGap.Pilot.Reeh
