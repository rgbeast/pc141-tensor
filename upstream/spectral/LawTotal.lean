module

public import LawSupport
public import TensorWightman.SpectralMeasure

@[expose] public section

/-! Strong continuity of all translation orbits from scalar
continuity at zero on any total family. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {M : Motion E} {μ ν : Measure H4} {u v : E} {S T : Set H4}
open Bochner

variable {I : Type} {a : I → E}

abbrev Total (a : I → E) :=
  TensorWightman.QFT.Last.Total a

export TensorWightman.QFT.Last (regular_at_zero)

lemma Total.regular (hd : Total a)
    (h : ∀ i, ContinuousAt (fun x => ⟪a i,M.shift x (a i)⟫_ℂ) 0) (u : E) :
    Regular M u :=
  TensorWightman.QFT.Last.Total.regular hd h u

end SpinGap.Pilot.Last
