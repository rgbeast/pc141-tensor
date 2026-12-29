module

public import WeakCauchy
public import Residual
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Holomorphy and uniqueness on a complex line in the damping domain. -/
@[expose] public section

namespace SpinGap.Residual

export TensorWightman.Residual
  (interior interior_open interior_convex packet packet_apply packet_near packet_cont
   line domain line_cont domain_open domain_connected line_analytic line_zero)

namespace Damped
export TensorWightman.Residual.Damped (perturb)
end Damped

end SpinGap.Residual

#print axioms SpinGap.Residual.packet_cont
#print axioms SpinGap.Residual.line_analytic
#print axioms SpinGap.Residual.line_zero
