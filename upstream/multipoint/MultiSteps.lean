module

public import PilotRapidity
public import TensorWightman.Continuation

/-! Ordered differences, positive gaps and the choice of a first gap. -/
@[expose] public section

namespace SpinGap.Pilot.Multi

export TensorWightman.QFT.Multi
  (jump jump_zero jump_succ delta lead rel rel_zero rel_succ gaps gaps_zero gaps_succ unitTime
   clock ranks rank_diffs ordered gaps_positive delta_first jump_ordered gaps_cont order_open
   lift lift_apply lift_gaps times places times_apply places_apply split_points delta_place
   delta_time displaced gaps_add gaps_shift)

end SpinGap.Pilot.Multi
