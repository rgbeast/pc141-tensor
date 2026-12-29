module

public import MultiMain
public import TensorWightman.Schwinger

@[expose] public section

/-! Pass to the polynomial domain and derive strong continuity from vacuum distributions. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Wightman
open Profile
open Corr (SpaceTest)
open Flux (Ix)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {d : Last.Data E}

abbrev FieldsOn (d : Last.Data E) (L : Type) [AddCommGroup L] [Module ℂ L] :=
  TensorWightman.QFT.Wightman.FieldsOn d L

namespace FieldsOn
export TensorWightman.QFT.Wightman.FieldsOn (mk)
end FieldsOn

end SpinGap.Pilot.Wightman
