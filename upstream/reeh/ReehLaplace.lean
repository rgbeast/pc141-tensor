module

public import ReehTrace
public import TensorWightman.LocalSpectrum

@[expose] public section

/-! Holomorphic extension of a one-dimensional positive-frequency
coefficient, with no moment or decay hypothesis on the finite spectral law. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Reeh

export TensorWightman.QFT.Reeh
  (osc osc_deriv osc_norm osc_le osc_cost laplace laplace_meas laplace_le laplace_bound)

open Profile Last Last.Bochner
open Complex (I)
variable {z : ℂ} {t a : ℝ}

variable {μ : Measure H4} {g : H4 → ℂ} {b : H4 → ℝ}
variable (hg : Integrable g μ) (hc : Continuous b) (hp : ∀ᵐ p ∂μ, 0 ≤ b p)
include hg hp hc in
theorem laplace_hol : Hol (laplace μ g b) :=
  TensorWightman.QFT.Reeh.laplace_hol hg hc hp

end SpinGap.Pilot.Reeh
