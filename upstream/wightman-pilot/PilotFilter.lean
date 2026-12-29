module

public import PilotGaps
public import TensorWightman.Support

@[expose] public section

/-! Smooth filtering of a translation matrix element. Only the
diagonal spectral law is assumed. -/

namespace SpinGap.Pilot.Spectral
export TensorWightman.QFT.Spectral (ae_cone diag diag_zero diag_int polar filtered_zero)
end SpinGap.Pilot.Spectral
