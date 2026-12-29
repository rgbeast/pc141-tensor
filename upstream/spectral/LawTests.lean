module

public import LawTransform
public import TensorWightman.Positive

@[expose] public section

/-! Real compact tests and smooth separation on momentum space. -/

namespace SpinGap.Pilot.Last.Bochner
export TensorWightman.QFT.Last.Bochner (realTests D)
end SpinGap.Pilot.Last.Bochner
namespace SpinGap.Pilot.Last.Bochner.D
export TensorWightman.QFT.Last.Bochner.D
  (smooth compact cont add_at sub_at scale_at zero_at complex complex_at complex_add
   complex_scale mul square square_at plateau separate)
end SpinGap.Pilot.Last.Bochner.D
