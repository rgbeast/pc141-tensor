module

public import PilotKernelSeries
public import TensorWightman.Kernel

@[expose] public section

/-! The Schwartz kernel theorem for a continuous bilinear map
with one arbitrary four-dimensional factor and Banach target. -/

namespace SpinGap.Pilot.Tests
export TensorWightman.QFT.Tests (tensorBound_cont tensor_sn tensor_cont tensorLeft tensorRight)
end SpinGap.Pilot.Tests
namespace SpinGap.Pilot.Tests.Pairing
export TensorWightman.QFT.Tests.Pairing
  (extend_tensor pre kernel kernel_tensor inCoordinates jointMap jointMap_tensor)
end SpinGap.Pilot.Tests.Pairing
