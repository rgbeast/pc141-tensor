module

public import PilotPanel

/-! Laplacians in the first factor and the corresponding Fourier polynomial. -/
@[expose] public section

namespace SpinGap.Pilot.Tests

export TensorWightman.QFT.Tests
  (diff firstDiff transform_diff firstDiff_tensor lap lap₂ square lap_tensor forward_lap
   iterateL iterateL₂ iterate_tensor iterate_transform smooth_square square_scale square_ne)

end SpinGap.Pilot.Tests
