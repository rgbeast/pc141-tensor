module

public import PilotWords
public import TensorWightman.Kernel

@[expose] public section

/-! The change from momenta conjugate to the positions to momenta
conjugate to gaps. A translation in one gap acts on a whole suffix. -/

namespace SpinGap.Pilot.Lists
export TensorWightman.QFT.Lists
  (sums sums_zero sums_succ sums_inj linear gaps pull push pull_push push_pull elementary
   elem_dense)
end SpinGap.Pilot.Lists
