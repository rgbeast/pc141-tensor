module

public import PilotZeroGap
public import TensorWightman.Reflection

@[expose] public section

/-! Moving the innermost factor across the scalar product. A cut
represents the reversed left word followed by the right word. -/

namespace SpinGap.Pilot.Lists
export TensorWightman.QFT.Lists (Cut)
end SpinGap.Pilot.Lists
namespace SpinGap.Pilot.Lists.Cut
export TensorWightman.QFT.Lists.Cut
  (start step atLength join pieces pieces_join join_pieces linear split block pair pair_eval
   sum_pieces zero_sum sum_causal tail_causal carriers)
end SpinGap.Pilot.Lists.Cut
