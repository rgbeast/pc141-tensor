module

public import MultiApprox
public import TensorWightman.Schwinger

@[expose] public section

/-! Canonical positive-time vectors, including ties. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Wightman.Multiplet
open TensorWightman.QFT.Wightman.Multiplet (os time)
open Profile Tube
open Multi
open Fields (Args turn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : Wightman.System d L} {n : ℕ}
    {Tag : Type} {r : Tag → ℕ} (M : Wightman.Multiplet W r)

open scoped Classical

theorem os_gram (hw : W.Fixed) {F G : Config r} (hf : Upper F) (hg : Upper G) :
    ⟪M.os F,M.os G⟫_ℂ = M.evaluate (theta F + G) :=
  TensorWightman.QFT.Wightman.Multiplet.os_gram M hw hf hg

end SpinGap.Pilot.Wightman.Multiplet
