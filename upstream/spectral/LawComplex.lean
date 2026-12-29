module

public import LawRepresent
public import TensorWightman.Bochner

@[expose] public section

/-! Complex compact test functions determine the translation
coefficient. Construct the candidate spectral measure first. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v : E} {S T : Set H4}
namespace Bochner
open scoped FourierTransform

export TensorWightman.QFT.Last.Bochner (realPart imagPart parts)

namespace Regular
abbrev lawMeasure (h : Regular M u) := TensorWightman.QFT.Last.Bochner.Regular.lawMeasure h
variable (h : Regular M u)

lemma compact_eval (a : Test) (ha : HasCompactSupport ⇑a) :
    read M u a = ∫ p, a p ∂h.lawMeasure :=
  TensorWightman.QFT.Last.Bochner.Regular.compact_eval h a ha

end Regular

end Bochner
end SpinGap.Pilot.Last
