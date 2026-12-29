module

public import MultiPhase
public import MultiTilt
public import TensorWightman.Boundary

@[expose] public section

/-! From a common ordered reading to a continuous boundary near simultaneous real points. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Multi
open Profile Tube
variable {n : ℕ}

export TensorWightman.QFT.Multi (scaled scaled_zero scaled_place scaled_time)

lemma scaled_perm (x : Points n) (t : ℝ) (p : Perm n) :
    (scaled x t) ∘ p = scaled (x ∘ p) t := rfl

end SpinGap.Pilot.Multi
