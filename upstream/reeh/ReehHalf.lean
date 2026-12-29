module

public import ClustMain
public import TensorWightman.LocalSpectrum

@[expose] public section

/-! A maximum bound on a closed half-plane, with a vanishing
condition at infinity. The bound is inherited entirely from the real line. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Reeh

export TensorWightman.QFT.Reeh (upper closed open_upper closed_upper subset real_mem approach Small)

namespace Small
export TensorWightman.QFT.Reeh.Small (sub)
end Small

open Profile Last Last.Bochner
open Metric
abbrev Hol (f : ℂ → ℂ) : Prop :=
  TensorWightman.QFT.Reeh.Hol f

namespace Hol
export TensorWightman.QFT.Reeh.Hol (mk)
end Hol

variable {f g : ℂ → ℂ} {C : ℝ}

lemma Hol.maximum (h : Hol f) (k : Small f) (hc : 0 < C)
    (hr : ∀ t : ℝ, ‖f t‖ ≤ C) (z : ℂ) (hz : z ∈ closed) : ‖f z‖ ≤ C :=
  TensorWightman.QFT.Reeh.Hol.maximum h k hc hr z hz

end SpinGap.Pilot.Reeh
