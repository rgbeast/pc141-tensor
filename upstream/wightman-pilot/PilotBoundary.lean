module

public import PilotCurve
public import OscillatoryTests
public import TensorWightman.Translation

/-! Boundary limits of damped Schwartz tests. -/
@[expose] public section

namespace SpinGap.Pilot.Boundary

export TensorWightman.QFT.Boundary
  (delta Nonpositive collar delta_smooth delta_jet cost cost_nn cost_le mul_jet
   DampedFamily seminorm_error test_limit scale_interior nonpositive weak_limit)

end SpinGap.Pilot.Boundary
