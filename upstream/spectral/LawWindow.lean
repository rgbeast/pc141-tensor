module

public import LawComplex
public import TensorWightman.Bochner

@[expose] public section

/-! Modulation and dilation of a compact momentum window. The
Jacobian in dimension four cancels between the two integrals. -/

namespace SpinGap.Pilot.Last.Bochner
export TensorWightman.QFT.Last.Bochner
  (smooth_mode dilate complex_support window window_support window_at window_origin mode_cancel
   window_transform localAverage read_window)
end SpinGap.Pilot.Last.Bochner
