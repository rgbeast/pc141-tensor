module

public import MultiSteps
public import PilotRealLines
public import TensorWightman.Continuation

@[expose] public section

/-! Open Euclidean ordering chambers and the free initial vacuum gap. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Multi
open Profile Tube
open Pairing
variable {n : ℕ}

abbrev Tilt :=
  TensorWightman.QFT.Multi.Tilt

namespace Tilt
export TensorWightman.QFT.Multi.Tilt (mk quarter)

open TensorWightman.QFT.Multi.Tilt (project_eq quarter)
variable (A : Tilt)

lemma move_at (x : Points n) (i : Fin n) : A.move n x i = A.turn (x i) := rfl

lemma quarter_project (a : Axis) (p : Four) :
    (quarter a).project p = dot a.e p.2 := by
  simp only [project_eq,quarter,Real.cos_pi_div_two,Real.sin_pi_div_two,zero_mul,one_mul,zero_add]

end Tilt

abbrev Free (a b : Axis) :=
  TensorWightman.QFT.Multi.Free a b

lemma Free.symm {a b : Axis} (h : Free a b) : Free b a := by
  obtain ⟨x,hx,hy⟩ := h.solve 1 0
  exact ⟨x,hy,by rw [hx]; exact one_ne_zero⟩

export TensorWightman.QFT.Multi (Perm permute)

lemma permute_eq (π₁ : Perm n) (x : Points n) : permute π₁ x = x ∘ π₁ := rfl

export TensorWightman.QFT.Multi (chamber_inj Instant instant_parts)

namespace Instant
export TensorWightman.QFT.Multi.Instant (permute)
end Instant

export TensorWightman.QFT.Multi (ordered_rank witness)
end SpinGap.Pilot.Multi
