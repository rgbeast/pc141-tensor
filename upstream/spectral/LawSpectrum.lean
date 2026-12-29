module

public import LawCluster
public import TensorWightman.Representation

@[expose] public section

/-! Translation data in terms of scalar tests on a total family.
No spectral measure, scalar or operator valued, is an input. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v : E} {S T : Set H4}
open Bochner

variable {I : Type} {a : I → E} {o : Vacuum.State E}

abbrev VacuumTests (M : Motion E) (o : Vacuum.State E) (a : I → E) : Prop :=
  TensorWightman.QFT.Last.VacuumTests M o a

namespace VacuumTests
export TensorWightman.QFT.Last.VacuumTests (mk)

variable (t : VacuumTests M o a)

theorem excluded (hs : IsOpen S) :
    t.scalar.P S = 0 ↔ ∀ i, SpectralZero (fun x => ⟪a i,M.shift x (a i)⟫_ℂ) S :=
  TensorWightman.QFT.Last.VacuumTests.excluded t hs

abbrev data (t : VacuumTests M o a) : Data E :=
  TensorWightman.QFT.Last.VacuumTests.data t

theorem unique_measure (J : Joint E) (hJ : ∀ v, Law M v (J.diagonal v)) (hS : MeasurableSet S) :
    J.projection S = t.data.J.projection S :=
  TensorWightman.QFT.Last.VacuumTests.unique_measure t J hJ hS

end VacuumTests

end SpinGap.Pilot.Last
