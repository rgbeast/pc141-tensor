module

public import SchwartzIntegral

/-! The Cauchy integral argument is proved in Tensor Wightman. -/
@[expose] public section

namespace SpinGap.SchwartzIntegral
export TensorWightman.SchwartzIntegral (contour contour_cont contour_sum cauchy analytic)
end SpinGap.SchwartzIntegral

#print axioms SpinGap.SchwartzIntegral.contour_sum
#print axioms SpinGap.SchwartzIntegral.cauchy
#print axioms SpinGap.SchwartzIntegral.analytic
