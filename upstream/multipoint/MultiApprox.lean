module

public import MultiConfig
public import TensorWightman.Schwinger

@[expose] public section

/-! Strict approximations and continuity of the doubled Schwinger evaluations. -/

namespace SpinGap.Pilot.Multi
export TensorWightman.QFT.Multi
  (full_pos strict_upper full_strict pos_upper positive_sort stagger stagger_tendsto
   stagger_strict nearby small nearby_tends nearby_strict join_cont rt_cont)
end SpinGap.Pilot.Multi
namespace SpinGap.Pilot.Wightman.Multiplet.StrictState
export TensorWightman.QFT.Wightman.Multiplet.StrictState (upper)
end SpinGap.Pilot.Wightman.Multiplet.StrictState
