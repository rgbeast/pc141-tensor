module

public import LawTotal
public import TensorWightman.Representation

@[expose] public section

/-! Clustering of word pairs along a single sequence suffices for
uniqueness of the translation-invariant vacuum. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {M : Motion E} {μ ν : Measure H4} {u v : E} {S T : Set H4}

variable {I : Type} {a : I → E} {o : Vacuum.State E}

abbrev Clusters (M : Motion E) (o : Vacuum.State E) (a : I → E) :=
  TensorWightman.QFT.Last.Clusters M o a

theorem Clusters.unique (h : Clusters M o a) (hd : Total a) (u : E)
    (hu : ∀ x, M.shift x u = u) : ∃ c : ℂ, c • o.Ω = u :=
  TensorWightman.QFT.Last.Clusters.unique h hd u hu

end SpinGap.Pilot.Last
