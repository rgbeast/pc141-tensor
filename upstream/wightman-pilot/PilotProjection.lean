module

public import PilotGram
public import TensorWightman.Cyclic
import TensorWightman.SpectralLimits

@[expose] public section

/-! Spectral projections become characteristic functions. -/

open MeasureTheory Filter Topology Set Function
open scoped InnerProductSpace ENNReal
noncomputable section
namespace SpinGap.Pilot.PVM.Family
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {P : PVM E} (F : Family P)

lemma sub (u v : E) : ∀ᵐ x ∂F.measure, F.ψ (u - v) x = F.ψ u x - F.ψ v x :=
  F.psi_sub u v

lemma scale (r : ℝ) (u : E) : ∀ᵐ x ∂F.measure, F.ψ (r • u) x = r • F.ψ u x := by
  simpa only [Complex.coe_smul, Complex.real_smul] using F.psi_smul (r : ℂ) u

end SpinGap.Pilot.PVM.Family
