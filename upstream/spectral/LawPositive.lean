module

public import LawFunctional
public import TensorWightman.Positive

@[expose] public section

/-! Positivity on moduli squared is the norm identity for a smeared
unitary orbit. All changes of integration order use absolute bounds. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v : E} {S T : Set H4}
namespace Bochner
open scoped FourierTransform

namespace Regular
variable (h : Regular M u) (a : Test)
include h

theorem square (b : Test) (hb : ∀ p, b p = conj (a p) * a p) :
    read M u b = ⟪vector M u a,vector M u a⟫_ℂ :=
  TensorWightman.QFT.Last.Bochner.Regular.square h a b hb

end Regular

end Bochner
end SpinGap.Pilot.Last
