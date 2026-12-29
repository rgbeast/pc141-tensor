module

public import PilotDirectional
public import TensorWightman.Boosts

/-! Mixed derivatives and power series of the Fourier–Laplace transform. -/
@[expose] public section

namespace SpinGap.Pilot.Joint

export TensorWightman.QFT.Joint
  (times weighted times_apply weighted_apply weighted_update mixed mixed_estimate
   Control control diagonal)

namespace Control
export TensorWightman.QFT.Joint.Control
  (mk C R Cpos Rpos sub bound M estimate series series_apply norm_series r r_pos r_small radius)
end Control

end SpinGap.Pilot.Joint
