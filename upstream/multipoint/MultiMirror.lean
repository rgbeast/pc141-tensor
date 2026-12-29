module

public import MultiShift
public import TensorWightman.Schwinger

@[expose] public section

/-! Two commuting conjugate reflections on labeled configurations. -/

namespace SpinGap.Pilot.Multi
export TensorWightman.QFT.Multi
  (change_id rt_twice rx_twice theta_theta rho_rho rho_add orient_add rho_theta rho_time
   theta_space theta_orient quarter_inj Ahead Behind)
end SpinGap.Pilot.Multi
namespace SpinGap.Pilot.Multi.Simple
export TensorWightman.QFT.Multi.Simple (theta rho orient)
end SpinGap.Pilot.Multi.Simple
namespace SpinGap.Pilot.Multi.Upper
export TensorWightman.QFT.Multi.Upper (rho merge)
end SpinGap.Pilot.Multi.Upper
namespace SpinGap.Pilot.Multi.Ahead
export TensorWightman.QFT.Multi.Ahead (upper behind)
end SpinGap.Pilot.Multi.Ahead
namespace SpinGap.Pilot.Multi.Behind
export TensorWightman.QFT.Multi.Behind (ahead separate theta shift merge)
end SpinGap.Pilot.Multi.Behind
