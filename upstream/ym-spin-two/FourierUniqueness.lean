module

public import OscillatoryTests
public import Vacuum
public import TensorWightman.Fourier

/-! Fourier reconstruction from a single damped slice. -/
@[expose] public section

namespace SpinGap.Residual

export TensorWightman.Residual
  (planeWave waves waves_apply waves_re undamp reconstruct compact_zero slice_unique)

end SpinGap.Residual

#print axioms SpinGap.Residual.reconstruct
#print axioms SpinGap.Residual.compact_zero
#print axioms SpinGap.Residual.slice_unique
