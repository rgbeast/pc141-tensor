module

public import DampedHolomorphy
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! Schwartz bounds for imaginary translations. -/
@[expose] public section

namespace SpinGap.Residual

export TensorWightman.Residual
  (jet_size exp_jet translate_power translate_mem translate_bound translated_tests)

end SpinGap.Residual

#print axioms SpinGap.Residual.jet_size
#print axioms SpinGap.Residual.translate_bound
#print axioms SpinGap.Residual.translated_tests
