module

public import PilotRapidity

@[expose] public section

/-! Wick rotation inside the strict tube for any number of ordered gaps. -/
open MeasureTheory Set Filter Topology Metric
open scoped Real
noncomputable section
namespace SpinGap.Pilot
open Profile Pairing Tube
variable {n : ℕ}

export TensorWightman.QFT (interpolate_pos euclideanTest Dist value)

namespace Axis
export TensorWightman.QFT.Axis (positive_arc rotate_value)

variable (d : Axis)

/-- There is a holomorphic germ at every point of the rotation arc. -/
theorem analytic_arc (W : Dist n) {y : Points n} {θ : ℝ} (hy : y ∈ positive n)
    (hθ : |θ| < π) (hr : d.rotate y θ ∈ positive n) {t : ℝ} (ht : t ∈ uIcc 0 θ) :
    AnalyticAt ℂ (fun z => W (Residual.packet (Cone.cone n) (d.orbitForm y z)))
      (t * Complex.I) := by
  apply curve_analytic W (d.form_cont y) (d.form_diff y)
  rw [form_imag]
  exact Cone.damping (d.positive_arc hy hθ hr ht)

end Axis
end SpinGap.Pilot
