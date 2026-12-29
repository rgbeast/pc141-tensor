module

public import PilotShift

@[expose] public section

/-! Identify both one-insertion states with length-one words constructed
directly from the common-domain fields, before using Wightman positivity. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Wightman.System
open TensorWightman.QFT.Wightman.System (flip lower smear letters)
open Corr (SpaceTest fromMom forward)
open Profile Tube
open Modulation (Test)
open SchwartzIntegral (sn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : System d L} {n : ℕ}

open Corr (oneTest onMom)

lemma first_join (F : RawTest 1) :
    flip 1 F = Lists.elementary (fun _ : Fin 1 => onMom F) := by
  apply SchwartzMap.ext
  intro q
  obtain ⟨p,rfl⟩ := (Lists.gaps 1).surjective q
  have hg : Lists.gaps 1 p = p := by
    funext i
    rw [Subsingleton.elim i 0]
    change Lists.sums p 0 = _
    simp [Lists.sums_zero]
  have he : Lists.elementary (fun _ : Fin 1 => onMom F) (Lists.gaps 1 p) =
      Lists.simple (fun _ : Fin 1 => onMom F) p :=
    congrArg (Lists.simple (fun _ : Fin 1 => onMom F)) ((Lists.gaps 1).symm_apply_apply p)
  rw [he,hg,Lists.simple_eval,Fintype.prod_unique]
  change F (lower 1 p) = F (Corr.down (p 0))
  apply congrArg F
  funext j
  rw [Subsingleton.elim j 0]
  rfl

theorem one (W : System d L) (i : L) (x : Four) :
    W.point (fun _ : Fin 1 => i) (Pair.single x) =
      W.vec i (smear (onMom (oneTest x))) := by
  let j := fun _ : Fin 1 => i
  let g := fun _ : Fin 1 => onMom (oneTest x)
  refine (congrArg (W.momentum j) (first_join (oneTest x))).trans ((W.on_elements j g).trans ?_)
  have ht (k : Fin 0 → L) (f : Fin 0 → SpaceTest) : W.letters k f = W.Ω := by
    simp only [letters,List.ofFn_zero,word]
  rw [W.cons,ht]
  rfl

end SpinGap.Pilot.Wightman.System

namespace SpinGap.Pilot.Wightman.StressTensor
open TensorWightman.QFT.Wightman.Multiplet (label)
open TensorWightman.QFT.Wightman.System (vec)
open Profile Tube
open Fields (Args)
open Tensor (I2)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : System d L} (A : StressTensor W)

def state (u : Args Stress.rank) (x : Four) :=
  W.point (fun _ : Fin 1 => A.multiplet.label u) (Pair.single x)

theorem state_eq (u : Args Stress.rank) (x : Four) :
    A.state u x = A.operators.vectors.atTime x u := by
  rw [state,W.one,label,contract]
  simp only [vec,map_sum,LinearMap.sum_apply,_root_.map_smul,LinearMap.smul_apply,
    Submodule.coe_sum,Submodule.coe_smul_of_tower]
  rfl

/-- A quarter turn away from the diagonal, including simultaneous
equal-time pairs. The time and space reflections act on the first index. -/
theorem axes {q : Four} (hq : q ≠ 0) :
    A.S (Corr.quarter alongX q) =
      !![A.S q 1 1, -A.S q 1 0; -A.S q 0 1, A.S q 0 0] ∧
    Tensor.timeSign * A.S (Corr.quarter alongX q) =
      Tensor.act Tensor.J (Tensor.spaceSign * A.S q) :=
  Stress.axis_change A.operators A.tensorial hq

theorem time {x y : Four} (hx : 0 < x.1) (hy : 0 < y.1) (i j : I2) :
    (Tensor.timeSign * A.S (y - Corr.rt x)) i j =
      ⟪A.state (Stress.comp i) x,A.state (Stress.comp j) y⟫_ℂ := by
  rw [state_eq,state_eq]
  exact Stress.time_gram A.operators hx hy i j

def along (u : Args Stress.rank) (x : Four) :=
  A.state (Corr.toTime alongX u) (Corr.quarter alongX x)

theorem space {x y : Four} (hx : 0 < x.2.1) (hy : 0 < y.2.1) (i j : I2) :
    (Tensor.spaceSign * A.S (y - Corr.rx alongX x)) i j =
      ⟪A.along (Stress.comp i) x,A.along (Stress.comp j) y⟫_ℂ := by
  rw [along,along,state_eq,state_eq]
  exact Stress.space_gram A.operators A.tensorial hx hy i j

theorem continuation (v : Space3) (i j : Args Stress.rank) :
    AnalyticOnNhd ℂ (fun z => Fields.S (Stress.kernel A.operators) v z i j) (Pair.slit v) :=
  Stress.holomorphic A.operators A.tensorial v i j

theorem punctured (i j : Args Stress.rank) :
    AnalyticOnNhd ℝ (fun q => Fields.euclid (Stress.kernel A.operators) q i j)
      {q : Four | q ≠ 0} :=
  Stress.euclidean A.operators A.tensorial i j

end SpinGap.Pilot.Wightman.StressTensor
