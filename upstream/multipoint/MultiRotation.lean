module

public import MultiMatch
public import TensorWightman.Euclidean

@[expose] public section

/-! All Euclidean plane rotations on the common section, including tied projections. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Multi
export TensorWightman.QFT.Multi (rotate rotate_apply rotate_perm rotate_zero rotate_add rotate_inj)
end SpinGap.Pilot.Multi

namespace SpinGap.Pilot.Wightman.Multiplet
open TensorWightman.QFT.Wightman.Multiplet (rotate space time)
open Profile Tube
open Multi
open Fields (Args turn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : Wightman.System d L} {n : ℕ}
    {Tag : Type} {r : Tag → ℕ} (M : Wightman.Multiplet W r)

/-- Covariance under all time-space turns, also at distinct events
with equal projected coordinates in either frame. -/
theorem schwinger_rotate (hw : W.Fixed) (a : Axis) (θ : ℝ) (u : Fin n → Args r)
    {x : Points n} (hx : Injective x) :
    M.schwinger u (a.rotate x θ) = M.schwinger (turn a θ ∘ u) x :=
  TensorWightman.QFT.Wightman.Multiplet.schwinger_rotate M hw a θ u hx

end SpinGap.Pilot.Wightman.Multiplet
