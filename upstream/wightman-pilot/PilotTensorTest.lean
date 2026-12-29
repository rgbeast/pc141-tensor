module

public import PilotProducts
public import TensorWightman.TensorProduct

/-! Separated tests on a product Schwartz space and estimates for slices. -/
@[expose] public section

namespace SpinGap.Pilot.Tests

export TensorWightman.QFT.Tests
  (comp_le weight tensorBound tensor_jet tensor tensor_apply translate_jet restrict_jet slice
   slice_bound restrict_diff slice_diff continuous_slice atSlice)

end SpinGap.Pilot.Tests
