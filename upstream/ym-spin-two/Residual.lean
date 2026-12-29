module

public import Reduction
public import TensorWightman.Carriers

/-! Smooth cutoff and damping estimates for general carriers. -/
@[expose] public section

namespace SpinGap.Residual

export TensorWightman.Residual
  (haarP regP negP conv_bound bumpP mask cutoff mask_local cutoff_smooth
   cutoff_bounds cutoff_one cutoff_support cutoff_jet_zero cutoff_product
   Form Damped weight signal jet_step coeff exp_diff weighted_diff coeff_diff jet_diff
   raw raw_diff test continuous_test test_near)

end SpinGap.Residual

#print axioms SpinGap.Residual.cutoff_product
#print axioms SpinGap.Residual.weight
#print axioms SpinGap.Residual.jet_step
#print axioms SpinGap.Residual.weighted_diff
#print axioms SpinGap.Residual.jet_diff
#print axioms SpinGap.Residual.raw_diff
#print axioms SpinGap.Residual.test
#print axioms SpinGap.Residual.continuous_test
#print axioms SpinGap.Residual.test_near
