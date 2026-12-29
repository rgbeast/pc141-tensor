module

public import PilotFourier
public import Mathlib.MeasureTheory.Integral.Pi
public import TensorWightman.Continuation

/-! Product tests shrinking in every real spacetime coordinate. -/
@[expose] public section

namespace SpinGap.Pilot.Multi

export TensorWightman.QFT.Multi
  (Events bump weight weight_nonneg weight_unit weight_smooth weight_small weight_compact
   productTest product_apply average_close local_limit)

end SpinGap.Pilot.Multi
