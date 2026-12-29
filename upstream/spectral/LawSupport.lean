module

public import LawBochner
public import TensorWightman.SpectralMeasure

@[expose] public section

/-! The scalar spectrum condition as a distributional support
condition on an open momentum region. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v : E} {S T : Set H4}
namespace Bochner
open scoped FourierTransform

export TensorWightman.QFT.Last.Bochner (SpectralZero compact_in_open)

namespace Regular
variable (h : Regular M u)

theorem spectral_zero_iff (hs : IsOpen S) :
    SpectralZero (fun x => ⟪u,M.shift x u⟫_ℂ) S ↔ h.lawMeasure S = 0 :=
  TensorWightman.QFT.Last.Bochner.Regular.spectral_zero_iff h hs

end Regular

end Bochner
end SpinGap.Pilot.Last
