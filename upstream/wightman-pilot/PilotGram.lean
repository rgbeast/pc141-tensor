module

public import PilotCyclic
public import TensorWightman.Cyclic

@[expose] public section

/-! Isometric identification of two total families with the same
Gram matrix. The closed span of the pairs is the graph. -/

namespace SpinGap.Pilot.Gram
export TensorWightman.QFT.Gram
  (generate graph agrees extend_right norm_eq left right gen Total onto unitary)
end SpinGap.Pilot.Gram
namespace SpinGap.Pilot.Gram.agrees
export TensorWightman.QFT.Gram.agrees (swap)
end SpinGap.Pilot.Gram.agrees
