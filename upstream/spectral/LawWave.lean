module

public import PilotAdapter
public import TensorWightman.Positive

@[expose] public section

/-! A scalar Fourier law refers only to a single matrix coefficient.
Translations use the original time-last coordinates. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {M : Motion E} {μ ν : Measure H4} {u v : E} {S T : Set H4}

export TensorWightman.QFT.Last
  (wave wave_continuous wave_fixed wave_zero wave_norm wave_add wave_star wave_mode wave_unique)

abbrev Law (M : Motion E) (u : E) (μ : Measure H4) : Prop :=
  TensorWightman.QFT.Last.Law M u μ

end SpinGap.Pilot.Last
