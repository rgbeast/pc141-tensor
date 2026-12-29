module

public import LawCyclic
public import TensorWightman.Bochner

@[expose] public section

/-! Spectral filtering on a single cyclic subspace. Matrix elements
against arbitrary vectors are absolutely continuous with respect to
the scalar law on the cyclic vector. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v : E} {S T : Set H4}

namespace Law
variable [IsFiniteMeasure μ] (h : Law M u μ)

lemma cross_wave (v : E) (x : H4) :
    (∫ p, h.cross v p * wave x p ∂μ) = ⟪u,M.shift x v⟫_ℂ :=
  TensorWightman.QFT.Last.Law.cross_wave h v x

end Law

end SpinGap.Pilot.Last
