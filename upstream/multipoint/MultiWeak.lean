module

public import MultiDomain
public import TensorWightman.Schwinger

@[expose] public section

/-! Scalar vacuum continuity in a single Schwartz slot implies Hilbert norm continuity on the cyclic domain. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Wightman.FieldsOn
open TensorWightman.QFT.Wightman.FieldsOn (truncateTest truncate_support)
open Profile
open Corr (SpaceTest)
open Flux (Ix)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {d : Last.Data E}
variable (F : FieldsOn d L)

theorem strong (i : L) (v : F.core) :
    Continuous (fun f => (F.restricted i f v : E)) :=
  TensorWightman.QFT.Wightman.FieldsOn.strong F i v

theorem separated (i j : L) (f g : SpaceTest) (h : Separate f g) (u : F.core) :
    F.restricted i f (F.restricted j g u) = F.restricted j g (F.restricted i f u) :=
  TensorWightman.QFT.Wightman.FieldsOn.separated F i j f g h u

/-- Restriction retains the original Hilbert space, representation,
joint projection-valued measure, vacuum and all smeared words. -/
abbrev system : System d L :=
  TensorWightman.QFT.Wightman.FieldsOn.system F

theorem same_words (l : List (L × SpaceTest)) :
    (word F.system.field F.system.Ω l : E) = (F.polynomial l : E) :=
  TensorWightman.QFT.Wightman.FieldsOn.same_words F l

end SpinGap.Pilot.Wightman.FieldsOn
