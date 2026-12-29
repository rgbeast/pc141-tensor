module

public import TensorWightman.Poincare
public import PilotComplete
public import PilotWResult

@[expose] public section

/-! Strong continuity of field products on the common domain.
Separate continuity is upgraded by the Baire theorem. -/

namespace SpinGap.Pilot.Products
export TensorWightman.QFT.Products (detect ext strong closed_small uniform joint)
end SpinGap.Pilot.Products
namespace SpinGap.Pilot.Wightman.System
export TensorWightman.QFT.Wightman.System (Prefix)
end SpinGap.Pilot.Wightman.System
namespace SpinGap.Pilot.Wightman.System.Prefix
export TensorWightman.QFT.Wightman.System.Prefix (mk push pair' linear continuous)
end SpinGap.Pilot.Wightman.System.Prefix
