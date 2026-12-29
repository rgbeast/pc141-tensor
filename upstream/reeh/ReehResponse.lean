module

public import ClustBumps
public import TensorWightman.ReehSchlieder

@[expose] public section

/-! The response uses the translation character without a 2π in
the exponent. Convolution becomes multiplication in this convention. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Reeh

export TensorWightman.QFT.Reeh
  (freq response mode_freq response_apply response_continuous response_bound response_shift
   center_even center_real_wave)

open Profile Last Last.Bochner
open Reconstruction Cluster ChargeBoundary
open Corr (SpaceTest)
variable {f g : SpaceTest} {U : Set H4} {r : ℝ}
theorem response_convolution (p : H4) (f g : SpaceTest) :
    response p (convolution f g) = response p f * response p g :=
  TensorWightman.QFT.Reeh.response_convolution p f g

lemma response_center (p : H4) :
    Tendsto (fun n => response p (center n)) atTop (𝓝 1) :=
  TensorWightman.QFT.Reeh.response_center p

end SpinGap.Pilot.Reeh
