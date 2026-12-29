module

public import LawAverage
public import LawData
public import TensorWightman.SpectralMeasure

@[expose] public section

/-! A finite positive scalar law for each continuous translation
orbit, with the characteristic function in the time-last convention. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v : E} {S T : Set H4}
namespace Bochner
open scoped FourierTransform

namespace Regular
export TensorWightman.QFT.Last.Bochner.Regular (finite)
variable (h : Regular M u)

theorem bochner : Law M u h.lawMeasure :=
  TensorWightman.QFT.Last.Bochner.Regular.bochner h

theorem total : (h.lawMeasure univ).toReal = ‖u‖ ^ 2 := by
  have he := h.bochner 0
  change (∫ p, wave 0 p ∂h.lawMeasure) = _ at he
  simp only [wave_zero,integral_const,Complex.real_smul,mul_one,M.shift_zero,
    inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow] at he
  exact Complex.ofReal_inj.mp he

end Regular

export TensorWightman.QFT.Last.Bochner (laws)
end Bochner
end SpinGap.Pilot.Last
