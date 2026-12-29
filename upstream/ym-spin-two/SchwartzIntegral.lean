module

public import TensorWightman.Schwartz
public import TensorWightman.Evaluation

/-! Compatibility names for the general integration results in Tensor Wightman. -/
@[expose] public section

namespace SpinGap

export TensorWightman (pointEvaluation pointEvaluation_apply)

namespace SchwartzIntegral

export TensorWightman.SchwartzIntegral
  (DerivSpace jet sn sn_cont jet_cont SummableTests avg total total_map fam sup_int
   approx approximate_map seminorm_error interchange)

namespace SummableTests
export TensorWightman.SchwartzIntegral.SummableTests (mk cont finite jet_int meas diff jets test)
end SummableTests

end SchwartzIntegral
end SpinGap

#print axioms SpinGap.SchwartzIntegral.SummableTests.jets
#print axioms SpinGap.SchwartzIntegral.SummableTests.test
#print axioms SpinGap.SchwartzIntegral.total_map
#print axioms SpinGap.SchwartzIntegral.approximate_map
#print axioms SpinGap.SchwartzIntegral.seminorm_error
#print axioms SpinGap.SchwartzIntegral.interchange
