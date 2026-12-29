module

public import MultiPhase
public import MultiTilt
public import PilotProducts
public import TensorWightman.Continuation

@[expose] public section

/-! Local commutativity at pairwise spacelike points, with independent tests on all slots. -/

namespace SpinGap.Pilot.Multi
export TensorWightman.QFT.Multi
  (spacelike open_spacelike localized local_separate localizedTests all_separate perm_word
   perm_letters originalValue perm_original)
end SpinGap.Pilot.Multi
namespace SpinGap.Pilot.Multi.Instant
export TensorWightman.QFT.Multi.Instant (spacelike)
end SpinGap.Pilot.Multi.Instant
