module

public import LawLayers
public import TensorWightman.Bochner

@[expose] public section

/-! The compact-content measure represents the given functional on
every smooth compact test. A uniform additive error disappears by
linearity under positive rescalings of the test. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v : E} {S T : Set H4}
namespace Bochner
open scoped FourierTransform

open D (layers level)
variable {L J : D →ₗ[ℝ] ℝ}

export TensorWightman.QFT.Last.Bochner (Compares estimate compare_values)

theorem Positive.represents (h : Positive L) (a : D) :
    L a = ∫ p, a p ∂h.measure :=
  TensorWightman.QFT.Last.Bochner.Positive.represents h a

end Bochner
end SpinGap.Pilot.Last
