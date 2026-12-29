module

public import FourierUniqueness
public import Covariance
public import TensorWightman.Fourier

/-! Schwartz approximation, uniqueness of Fourier coefficients and spacetime coordinates. -/
@[expose] public section

namespace SpinGap.Pilot

export TensorWightman.QFT
  (testOfCompact approximate measure_ext_schwartz mode expansion measure_ext_fourier
   mink character coeff continuous_character H4 coords dual phase coeff_mode coeff_ext)

end SpinGap.Pilot
