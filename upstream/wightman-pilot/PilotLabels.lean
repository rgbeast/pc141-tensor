module

public import PilotWordBoost
public import TensorWightman.Polarization

@[expose] public section

/-! Multilinearity of an ordered distribution as a function of the
component labels. No topology on the label space is needed. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section

namespace SpinGap.Pilot.Wightman
open Profile Tube
open Fields (Args Index weight act realBoost wick turn basis)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : System d L} {n : ℕ}
    {Tag : Type} {r : Tag → ℕ}

export TensorWightman.QFT.Wightman (contract contract_basis)

abbrev Multiplet (W : System d L) {Tag : Type} (r : Tag → ℕ) :=
  TensorWightman.QFT.Wightman.Multiplet W r

namespace Multiplet
export TensorWightman.QFT.Wightman.Multiplet (mk)
end Multiplet

end SpinGap.Pilot.Wightman
