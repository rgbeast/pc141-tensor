module

public import PilotProjection
public import TensorWightman.Cyclic

@[expose] public section

/-! Bounded Borel multipliers and identification of the original
translation representation, from the diagonal spectral formula alone. -/

open MeasureTheory Filter Topology Set Function
open scoped InnerProductSpace ENNReal
noncomputable section
namespace SpinGap.Pilot.PVM.Family
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {P : PVM E} (F : Family P)

open Diagonal

lemma exists_energy (f : ℝ → ℝ) (hf : Admissible f) :
    ∃ M : Operator.Op E, ∀ v, ∀ᵐ x ∂F.measure, F.ψ (M v) x = f (F.energy x) • F.ψ v x := by
  obtain ⟨hc,C,hb⟩ := hf
  have hm : Measurable (fun x => (f (F.energy x):ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (hc.measurable.comp F.measurable.fst)
  obtain ⟨M,hM⟩ := F.exists_mult _ hm (C := C)
    (fun x => by rw [Complex.norm_real,Real.norm_eq_abs]; exact hb _)
  refine ⟨M,fun v => ?_⟩
  filter_upwards [hM v] with x hx
  rw [hx,Complex.real_smul]

open scoped Classical in
def mult (f : ℝ → ℝ) : Operator.Op E :=
  if h : Admissible f then (F.exists_energy f h).choose else 0

theorem eval (f : ℝ → ℝ) (h : Admissible f) (v : E) :
    ∀ᵐ x ∂F.measure, F.ψ (F.mult f v) x = f (F.energy x) • F.ψ v x := by
  rw [mult,dite_eq_left h]
  exact (F.exists_energy f h).choose_spec v

end SpinGap.Pilot.PVM.Family
