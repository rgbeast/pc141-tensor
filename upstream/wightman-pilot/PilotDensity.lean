module

public import PilotExtension
public import TensorWightman.Kernel

@[expose] public section

/-! Uniqueness of the joint distribution by Fourier inversion on
compactly supported tests and removal of the tail. -/

namespace SpinGap.Pilot.Tests
export TensorWightman.QFT.Tests
  (phase_test phase_tensor dense_of_zero expand_test compact_zero tensor_zero tensor_dense
   tensor_ext)
end SpinGap.Pilot.Tests
