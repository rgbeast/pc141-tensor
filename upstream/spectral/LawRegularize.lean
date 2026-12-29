module

public import LawTests
public import LawPositive
public import TensorWightman.Positive

@[expose] public section

open scoped ContDiff

/-! Square regularization for nonnegative real compact tests.
The auxiliary cutoff is fixed as the regularization tends to zero. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v : E} {S T : Set H4}
namespace Bochner
open scoped FourierTransform

abbrev Positive (L : D →ₗ[ℝ] ℝ) : Prop :=
  TensorWightman.QFT.Last.Bochner.Positive L

namespace D
export TensorWightman.QFT.Last.Bochner.D (positive_of_square)
end D

namespace Regular
open TensorWightman.QFT.Last.Bochner.Regular (L)

lemma positive (h : Regular M u) : Positive h.L :=
  TensorWightman.QFT.Last.Bochner.Regular.positive h

end Regular

end Bochner
end SpinGap.Pilot.Last
