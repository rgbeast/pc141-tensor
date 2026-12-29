module

public import LawCut
public import TensorWightman.Bochner

@[expose] public section

/-! The law of a filtered vector is the original measure restricted
to the filter. This is derived from character identities. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v : E} {S T : Set H4}

export TensorWightman.QFT.Last (times_wave char_star)

namespace Law
variable [IsFiniteMeasure μ] (h : Law M u μ)

lemma restricted (hS : MeasurableSet S) : Law M (h.cut hS) (μ.restrict S) :=
  TensorWightman.QFT.Last.Law.restricted h hS

lemma cut_inter (hS : MeasurableSet S) (hT : MeasurableSet T) :
    (h.restricted hT).cut hS = h.cut (hS.inter hT) :=
  TensorWightman.QFT.Last.Law.cut_inter h hS hT

end Law

end SpinGap.Pilot.Last
