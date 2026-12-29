module

public import MultiStageI

@[expose] public section

/-! Concrete three-event checks of a cyclic change of order and simultaneous projection ties. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Multi
open Profile Tube

namespace Examples

open Pairing (dot)
open scoped Matrix

def lateral : Axis := ⟨(0,1,0),by norm_num [dot]⟩
def cycle : Perm 3 where
  toFun := ![1,2,0]
  invFun := ![2,0,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def triangle : Points 3 := ![(0,0,2,0),(0,1,0,0),(0,2,1,0)]
def mixed : Points 3 := ![(1,0,0,0),(2,0,0,0),(2,1,0,0)]

theorem triangle_x : (TensorWightman.QFT.Multi.Tilt.quarter alongX).chamber triangle := by
  rw [TensorWightman.QFT.Multi.Tilt.sorted]
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  simp only [comp_apply,Tilt.quarter_project]
  fin_cases i <;> norm_num [triangle,alongX,dot]

theorem triangle_y : (TensorWightman.QFT.Multi.Tilt.quarter lateral).chamber (triangle ∘ cycle) := by
  rw [TensorWightman.QFT.Multi.Tilt.sorted]
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  simp only [comp_apply,Tilt.quarter_project]
  fin_cases i <;> norm_num [triangle,cycle,lateral,dot]

theorem mixed_distinct : Injective mixed := by
  intro i j h
  have hh := congrArg (fun z : Four => z.1 + z.2.1) h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [mixed] at hh

theorem mixed_ties :
    (mixed 1).1 = (mixed 2).1 ∧ (TensorWightman.QFT.Multi.Tilt.quarter alongX).project (mixed 0) =
      (TensorWightman.QFT.Multi.Tilt.quarter alongX).project (mixed 1) := by
  rw [Tilt.quarter_project,Tilt.quarter_project]
  exact ⟨rfl,rfl⟩

open Multi
open Fields (Args turn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : Wightman.System d L} {n : ℕ}
    {Tag : Type} {r : Tag → ℕ} (M : Wightman.Multiplet W r)

lemma mixed_upper (u : Fin 3 → Args r) : Upper (pack u mixed) := by
  refine ⟨simple_pack.mpr mixed_distinct,?_⟩
  intro e he
  obtain ⟨i,rfl⟩ := mem_pack.mp he
  fin_cases i <;> norm_num [mixed]

/-- The first axis orders the vertices 0,1,2 and the second 1,2,0.
The two analytic readings coincide for every choice of field labels. -/
theorem cyclic_reading (hw : W.Fixed) (u : Fin 3 → Args r) :
    M.chart (TensorWightman.QFT.Multi.Tilt.quarter alongX) u triangle =
      M.chart (TensorWightman.QFT.Multi.Tilt.quarter lateral) (u ∘ cycle) (triangle ∘ cycle) :=
  (M.schwinger_at hw u triangle_x).symm.trans (M.schwinger_chart hw u cycle triangle_y)

theorem different_ties (hw : W.Fixed) (u v : Fin 3 → Args r) :
    AnalyticAt ℝ (M.schwinger u) mixed ∧
    ⟪M.os (pack u mixed),M.os (pack v mixed)⟫_ℂ =
      M.evaluate (theta (pack u mixed) + pack v mixed) :=
  ⟨M.schwinger_analytic hw u _ mixed_distinct,M.os_gram hw (mixed_upper u) (mixed_upper v)⟩

end Examples
end SpinGap.Pilot.Multi
