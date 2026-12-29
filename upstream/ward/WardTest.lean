module

public import WardCylinder
public import WardGeometry

@[expose] public section

open scoped ContDiff

/-! Compact support and differentiation of the product smearing in
the original real spacetime convention. -/
open MeasureTheory Set Filter Topology Function
open scoped Real InnerProductSpace
noncomputable section
namespace SpinGap.Pilot.ChargeBoundary
open Profile Tube
variable {n : ℕ}

open Wightman
open Corr (SpaceTest)
open Flux (Ix)
variable {α β γ : ℝ → ℝ} {b : Space3 → ℝ}

lemma test_as_product (hα : ContDiff ℝ ∞ α) (hc : HasCompactSupport α)
    (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b) :
    ⇑(stressTest α b hα hc hb hk) =
      Complex.ofRealCLM ∘ (cylinder 0 α b ∘ Last.pos.symm) := by
  funext x
  rw [stress_test_value,comp_apply,comp_apply,cylinder,Prod.fst_zero,Prod.snd_zero,sub_zero,sub_zero]
  exact (Complex.ofReal_mul _ _).symm

lemma stress_test_compact (hα : ContDiff ℝ ∞ α) (hc : HasCompactSupport α)
    (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b) :
    HasCompactSupport ⇑(stressTest α b hα hc hb hk) := by
  rw [test_as_product]
  exact ((cylinder_compact 0 hc hk).comp_homeomorph Last.pos.symm.toHomeomorph).comp_left
    (map_zero _)

lemma test_partial (hα : ContDiff ℝ ∞ α) (hc : HasCompactSupport α)
    (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b) (c : Ix) (z : H4) :
    partialLast c (stressTest α b hα hc hb hk) z =
      ↑(Flux.partialD c (cylinder 0 α b) (Last.pos.symm z)) := by
  have h := (cylinder_smooth 0 hα hb).differentiable (by simp) (Last.pos.symm z)
  have he := Complex.ofRealCLM.hasFDerivAt.comp z (h.hasFDerivAt.comp z Last.pos.symm.hasFDerivAt)
  rw [partialLast,LineDeriv.lineDerivOpCLM_apply,SchwartzMap.lineDerivOp_apply_eq_fderiv,test_as_product,he.fderiv,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  change Complex.ofReal (fderiv ℝ (cylinder 0 α b) (Last.pos.symm z)
    (Last.pos.symm (Last.pos (Null.U c)))) = _
  rw [Last.pos.symm_apply_apply,show Null.U c = Flux.axis c by fin_cases c <;> rfl]
  rfl

lemma test_time_difference (hα : ContDiff ℝ ∞ α) (hc : HasCompactSupport α)
    (hβ : ContDiff ℝ ∞ β) (hd : HasCompactSupport β)
    (hγ : ContDiff ℝ ∞ γ) (he : HasCompactSupport γ)
    (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b)
    (h : deriv γ = fun t => α t - β t) :
    partialLast 0 (stressTest γ b hγ he hb hk) =
      stressTest α b hα hc hb hk - stressTest β b hβ hd hb hk := by
  apply SchwartzMap.ext
  intro z
  have ht := cylinder_time 0 hγ hb (z 3) (z 0,z 1,z 2)
  rw [zero_add,h] at ht
  rw [test_partial,sub_apply,stress_test_value,stress_test_value]
  change (↑(Flux.partialD 0 (cylinder 0 γ b) (z 3,z 0,z 1,z 2)) : ℂ) = _
  rw [ht,sub_mul,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_mul]

lemma gradient_smooth (hb : ContDiff ℝ ∞ b) (k : Fin 3) : ContDiff ℝ ∞ (gradient b k) :=
  (hb.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma test_space (hα : ContDiff ℝ ∞ α) (hc : HasCompactSupport α)
    (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b) (k : Fin 3) :
    partialLast k.succ (stressTest α b hα hc hb hk) =
      stressTest α (gradient b k) hα hc (gradient_smooth hb k) (gradient_compact hk k) := by
  apply SchwartzMap.ext
  intro z
  have ht := cylinder_space 0 hα hb (z 3) (z 0,z 1,z 2) k
  rw [zero_add] at ht
  rw [test_partial,stress_test_value]
  change (↑(Flux.partialD k.succ (cylinder 0 α b) (z 3,z 0,z 1,z 2)) : ℂ) = _
  rw [ht,Complex.ofReal_mul]

end SpinGap.Pilot.ChargeBoundary
