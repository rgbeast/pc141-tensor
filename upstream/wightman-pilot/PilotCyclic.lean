module

public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import PilotBridge
public import Mathlib.MeasureTheory.Function.L2Space
public import TensorWightman.Cyclic

@[expose] public section

/-! An orthogonal family of cyclic spectral subspaces. We do not
assume separability or the existence of a multiplication model. -/

open MeasureTheory Filter Topology Set Function
open scoped InnerProductSpace ENNReal
noncomputable section
namespace SpinGap.Pilot.PVM
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P : PVM E)

abbrev Family :=
  TensorWightman.QFT.PVM.Family P

namespace Family
export TensorWightman.QFT.PVM.Family (mk)
end Family

end SpinGap.Pilot.PVM
