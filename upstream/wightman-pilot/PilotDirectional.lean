module

public import PilotCurve
public import Mathlib.Analysis.Complex.Liouville
public import TensorWightman.Translation

/-! Differentiation along a complex line and the Cauchy estimate for functionals. -/
@[expose] public section

namespace SpinGap.Pilot.Joint

export TensorWightman.QFT.Joint
  (Functional multR mult mult_apply partialD dcontour dcontour_sum weak_deriv point_deriv
   line_diff line_deriv partial_bound)

end SpinGap.Pilot.Joint
