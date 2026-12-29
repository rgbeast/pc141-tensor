module

public import ReehPieces
public import ReehRegion
public import TensorWightman.ReehSchlieder

@[expose] public section

/-! One real compact smooth test has strictly positive Fourier
response everywhere. Its support can be made arbitrarily small.
The construction is independent of all fields and their spectrum. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Reeh

export TensorWightman.QFT.Reeh (combined wave_integral)

open Profile Last Last.Bochner
open Reconstruction Cluster ChargeBoundary
open Corr (SpaceTest)
variable {f g : SpaceTest} {U : Set H4} {r : ℝ}
open Metric

export TensorWightman.QFT.Reeh (combined_inside combined_real)

theorem combined_response (N : ℕ) (p : H4) :
    (response p (combined N)).im = 0 ∧ 0 < (response p (combined N)).re :=
  TensorWightman.QFT.Reeh.combined_response N p

abbrev WaveTest (U : Set H4) (f : SpaceTest) : Prop :=
  TensorWightman.QFT.Reeh.WaveTest U f

namespace WaveTest
export TensorWightman.QFT.Reeh.WaveTest (mk)
end WaveTest

theorem wave_test (hU : U ∈ 𝓝 (0:H4)) : ∃ f, WaveTest U f :=
  TensorWightman.QFT.Reeh.wave_test hU

end SpinGap.Pilot.Reeh
