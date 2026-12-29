module

public import LawWindow
public import TensorWightman.Bochner

@[expose] public section

/-! The dilated windows exhaust momentum space. In translation
space their Fourier transforms recover a single matrix coefficient. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v : E} {S T : Set H4}
namespace Bochner
open scoped FourierTransform

export TensorWightman.QFT.Last.Bochner
  (bump plate plate_one plate_nonneg plate_le expanding unit_integral)

omit [CompleteSpace E] in
lemma Regular.average_limit (h : Regular M u) (x : H4) :
    Tendsto (localAverage M u plate x) atTop (𝓝 (coefficient M u x)) :=
  TensorWightman.QFT.Last.Bochner.Regular.average_limit h x

end Bochner
end SpinGap.Pilot.Last
