module

public import PilotShell
public import TensorWightman.TensorProduct

@[expose] public section

/-! Convergence of the kernel expansion on arbitrary Schwartz tests. -/

namespace SpinGap.Pilot.Tests.Pairing
export TensorWightman.QFT.Tests.Pairing
  (step depth majorant series lin sumCLM extend partial_sum extend_compact)
end SpinGap.Pilot.Tests.Pairing
