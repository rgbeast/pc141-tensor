module

public import ReehTrace
public import ReehDecay
public import TensorWightman.LocalSpectrum

@[expose] public section

/-! The one-dimensional uniqueness lemma with a general Hilbert
space bra. Analyticity is needed only after pairing with a dense family. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Reeh

export TensorWightman.QFT.Reeh (Growth damped damped_le)

open Profile Last Last.Bochner
open Metric
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {X : Type} [NormedAddCommGroup X]

export TensorWightman.QFT.Reeh (testing)

variable {v : ℝ → E} {N : ℕ} {C : ℝ}

export TensorWightman.QFT.Reeh (approximable)

theorem line_unique (hb : Growth v) (hd : Dense (testing v)) (u : E)
    (h : ∀ᶠ t : ℝ in 𝓝 0, ⟪u,v t⟫_ℂ = 0) (x : ℝ) : ⟪u,v x⟫_ℂ = 0 :=
  TensorWightman.QFT.Reeh.line_unique hb hd u h x

end SpinGap.Pilot.Reeh
