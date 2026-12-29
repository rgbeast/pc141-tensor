module

public import PilotBilinear
public import TensorWightman.TensorProduct

@[expose] public section

/-! A continuous distribution with a cutoff in one Fourier variable.
The order of growth in the radius is independent of the cutoff. -/

namespace SpinGap.Pilot.Tests.Pairing
export TensorWightman.QFT.Tests.Pairing
  (Joint power integrand integrand_cont order estimate cost uniform int integralMap constant
   norm_estimate panel applySecond recover panel_tensor)
end SpinGap.Pilot.Tests.Pairing
