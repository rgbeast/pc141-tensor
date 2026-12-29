module

public import LawSum
public import TensorWightman.SpectralMeasure

@[expose] public section

/-! The joint projection-valued measure is constructed from diagonal
scalar laws. No additivity or covariance across vectors is required. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v : E} {S T : Set H4}

abbrev ScalarLaws (M : Motion E) :=
  TensorWightman.QFT.Last.ScalarLaws M

namespace ScalarLaws
export TensorWightman.QFT.Last.ScalarLaws (mk)
variable (a : ScalarLaws M)

omit [CompleteSpace E] in
/-- Keep the local law notation on the shared scalar measures. -/
lemma law (u : E) : Law M u (a.μ u) :=
  TensorWightman.QFT.Last.ScalarLaws.law a u

lemma multiply (hS : MeasurableSet S) (hT : MeasurableSet T) (u : E) :
    a.P S (a.P T u) = a.P (S ∩ T) u :=
  TensorWightman.QFT.Last.ScalarLaws.multiply a hS hT u

abbrev joint : Joint E :=
  TensorWightman.QFT.Last.ScalarLaws.joint a

end ScalarLaws

end SpinGap.Pilot.Last
