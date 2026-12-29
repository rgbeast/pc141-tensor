module

public import LawRegularize
public import Mathlib.MeasureTheory.Measure.Content
public import TensorWightman.Positive

@[expose] public section

/-! A compact content associated to a positive functional on smooth
real tests. Disjoint additivity uses a smooth separator. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v : E} {S T : Set H4}
namespace Bochner
open scoped FourierTransform

open TopologicalSpace

export TensorWightman.QFT.Last.Bochner (Covers cost covers_exist)

variable {L : D →ₗ[ℝ] ℝ} {K J : Compacts H4}

export TensorWightman.QFT.Last.Bochner (le_cost)

namespace Positive

variable (h : Positive L)
include h

lemma add_disjoint (hd : Disjoint (K : Set H4) J) :
    cost L (K ⊔ J) = cost L K + cost L J :=
  TensorWightman.QFT.Last.Bochner.Positive.add_disjoint h hd

end Positive

end Bochner
end SpinGap.Pilot.Last
