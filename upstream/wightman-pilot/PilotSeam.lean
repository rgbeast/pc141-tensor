module

public import PilotAdjoint
public import TensorWightman.Reflection

@[expose] public section

/-! The Euclidean gap list of a reflected left word followed by
a right word. The first gap is a dummy positive gap for the vacuum. -/

namespace SpinGap.Pilot.Lists.Cut
export TensorWightman.QFT.Lists.Cut
  (absorb anchor fuse ready anchor_pos absorb_pos strict fuse_positive term energy energy_split
   term_zero zero_term energy_anchor energy_absorb transfer reflection)
end SpinGap.Pilot.Lists.Cut
