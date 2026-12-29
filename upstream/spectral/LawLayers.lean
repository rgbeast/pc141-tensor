module

public import LawBounds
public import TensorWightman.Bochner

@[expose] public section

/-! Smooth level sets with overlap by one step. They give uniform
order bounds for a positive test, relative to a compact plateau. -/

namespace SpinGap.Pilot.Last.Bochner.D
export TensorWightman.QFT.Last.Bochner.D
  (level level_nonneg level_le level_zero level_one level_overlap layers layers_at layers_point
   bound layers_control)
end SpinGap.Pilot.Last.Bochner.D
