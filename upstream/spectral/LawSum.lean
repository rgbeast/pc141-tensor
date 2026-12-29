module

public import LawRestricted
public import TensorWightman.SpectralMeasure

@[expose] public section

/-! Countable additivity in the Hilbert norm. The squared error of a
finite partial sum is exactly the scalar mass of the omitted set. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v : E} {S T : Set H4}

namespace Law
variable [IsFiniteMeasure μ] (h : Law M u μ)

theorem cut_sum (R : ℕ → Set H4) (hr : ∀ i, MeasurableSet (R i))
    (hd : Pairwise (fun i j => Disjoint (R i) (R j))) :
    HasSum (fun i => h.cut (hr i)) (h.cut (MeasurableSet.iUnion hr)) :=
  TensorWightman.QFT.Last.Law.cut_sum h R hr hd

end Law

end SpinGap.Pilot.Last
