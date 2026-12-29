module

public import PilotMultiplier
public import PilotModulation
public import TensorWightman.Translation

@[expose] public section

/-! Spectral localization of a vector-valued momentum distribution
from the translation law. This yields the support condition and
the pointwise multiplier law in one and the same representation. -/

open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal
noncomputable section
namespace SpinGap.Pilot
open Profile
open Modulation (Test product translate hat)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {P : PVM E} {A : Action E}

export TensorWightman.QFT (Intertwines)

namespace PVM.Family
open TensorWightman.QFT.PVM.Family (L law momentum translate)
variable (F : Family P)

variable {D : Test →L[ℂ] E}

lemma inject {u v : E} (he : F.ψ u =ᵐ[F.measure] F.ψ v) : u = v :=
  F.U.injective (Lp.ext he)

end PVM.Family

export TensorWightman.QFT (cone closed_cone norm_le_time heat_interior heat heat_value)

namespace PVM

namespace Family
variable (F : Family P) {D : Test →L[ℂ] E}

lemma amplitude_meas (D : Test →L[ℂ] E) : Measurable (F.amplitude D) :=
  (Complex.continuous_ofReal.measurable.comp
    (Real.continuous_exp.measurable.comp F.measurable.fst)).mul (F.measurable_ψ (D heat))

include F in
theorem carrier (h : A.Represents P.μ) (hp : P.Positive) (hd : Intertwines A D)
    (v : E) : Carriers.OnCompact cone ((innerSL ℂ v).comp D) := by
  intro f _ hz
  have he : D f = 0 := by
    apply F.inject
    apply Filter.EventuallyEq.trans _ F.psi_zero.symm
    filter_upwards [F.supported closed_cone.measurableSet hp,F.value h hp hd f] with x hx hu
    rw [hu,(hz _ hx).eq_of_nhds,zero_mul]
  rw [ContinuousLinearMap.comp_apply,he,map_zero]

end Family
end PVM
end SpinGap.Pilot
