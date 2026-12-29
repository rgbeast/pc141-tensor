module

public import PilotLabels
public import TensorWightman.Polarization

@[expose] public section

/-! Wick covariance for the vacuum distribution of any number of fields.
The endpoints must lie in the same ordering. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Wightman
open Profile Tube
open Fields (Args Index act realBoost wick turn basis)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : System d L} {n : ℕ}
    {Tag : Type} {r : Tag → ℕ}

namespace Multiplet
variable (M : Multiplet W r)

theorem quarter (hw : W.Fixed) (a : Axis) (u : Fin n → Args r)
    {y : Points n} (hy : y ∈ positive n) (hx : ∀ j, 0 < Pairing.dot a.e (y j).2) :
    M.reading u (a.rotate y (π/2)) = M.reading (turn a (π/2) ∘ u) y :=
  TensorWightman.QFT.Wightman.Multiplet.quarter M hw a u hy hx

end Multiplet

namespace StressTensor
variable (A : StressTensor W)

def multiplet : Multiplet W Stress.rank where
  C := A.name
  hermitian i := A.real _ _
  fixed x i := A.translation x _ _
  real := by
    intro a t i
    obtain ⟨j,k,rfl⟩ := label_cases i
    change W.onLabels (d.M.action.pureBoost (-a.param t)) (A.T j k) =
      ∑ m : Null.Choices, Fields.weight (Fields.realBoost a t (Fields.basis (Stress.label j k))) m •
      A.T (m 0) (m 1)
    rw [A.boostLaw,← Null.bij.sum_comp,Fintype.sum_prod_type]
    simp only [weight]
    rfl

end StressTensor
end SpinGap.Pilot.Wightman
