module

public import MultiSeam
public import TensorWightman.Euclidean

@[expose] public section

/-! Finite labeled configurations. Multisets keep track of the labels during regrouping. -/

namespace SpinGap.Pilot.Multi
export TensorWightman.QFT.Multi
  (Config tab pack Simple Upper mem_tab card_tab map_tab simple_pack represent pack_zero
   pack_one mem_pack upper_pack tab_succ pack_perm pack_perm_of_eq change change_pack
   change_comp change_add change_zero change_one theta translate theta_pack theta_add rt_inj
   tab_join pack_join rho orient)
end SpinGap.Pilot.Multi
namespace SpinGap.Pilot.Multi.Simple
export TensorWightman.QFT.Multi.Simple (change add)
end SpinGap.Pilot.Multi.Simple
namespace SpinGap.Pilot.Multi.Upper
export TensorWightman.QFT.Multi.Upper (separate)
end SpinGap.Pilot.Multi.Upper
