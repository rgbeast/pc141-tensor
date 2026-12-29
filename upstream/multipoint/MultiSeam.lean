module

public import MultiRotation
public import PilotAgreement
public import TensorWightman.Euclidean
public import TensorWightman.EuclideanStates

@[expose] public section

/-! The reflected Gram word in absolute event coordinates and the stress pair restriction. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Multi
open Profile Tube
variable {n m l : ℕ}
open Lists (Cut)
open Corr (rt)
open TensorWightman.QFT.Wightman.System (prepend)

lemma delta_inj (n : ℕ) : Injective (delta n) :=
  TensorWightman.QFT.EuclideanStates.delta_injective n

def differences (n : ℕ) : Points n ≃L[ℝ] Points n :=
  TensorWightman.QFT.EuclideanStates.gapsMap n

lemma delta_inv (x : Points n) : delta n ((differences n).symm x) = x :=
  (differences n).apply_symm_apply _

export TensorWightman.QFT.Multi
  (rt_sub shift delta_shift zero_prepend shift_head shift_tail anchor_formula shifted_join seam)
end SpinGap.Pilot.Multi

namespace SpinGap.Pilot.Wightman.Multiplet
open TensorWightman.QFT.Wightman.Multiplet (beyond chart reflected rotate_positive spaceReflected)
open Profile Tube
open Multi
open Fields (Args turn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : Wightman.System d L} {n : ℕ}
    {Tag : Type} {r : Tag → ℕ} (M : Wightman.Multiplet W r)
open Lists (Cut)
variable {m l : ℕ}

lemma delta_lift (f : Four →L[ℝ] Four) (x : Points n) :
    delta n (f ∘ x) = f ∘ delta n x := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ n =>
    rw [delta_first,delta_first x]
    exact (lift_gaps f (x 0) x).symm

theorem gram_space (D : Cut n m l) (hw : W.Fixed) (a : Axis)
    (u : Fin n → Args r) (v : Fin m → Args r) {x : Points n} {y : Points m}
    (hx : beyond a (delta n x)) (hy : beyond a (delta m y)) :
    M.schwinger (spaceReflected D a u v) (D.join (Corr.rx a ∘ x) y) =
    ⟪M.spaceState a u (delta n x),M.spaceState a v (delta m y)⟫_ℂ := by
  let z := D.join (Corr.rx a ∘ x) y
  let A := TensorWightman.QFT.Multi.Tilt.quarter a
  have he : A.move l z =
      D.join (Corr.rt ∘ Corr.quarter a ∘ x) (Corr.quarter a ∘ y) := by
    change Corr.quarter a ∘ z = _
    rw [show z = D.join (Corr.rx a ∘ x) y from rfl,D.join_map]
    exact congrArg (fun f => D.join f (Corr.quarter a ∘ y))
      (funext fun i => Corr.quarter_rx a (x i))
  have hg : gaps unitTime (A.move l z) =
      D.fuse (a.rotate (delta n x) (π/2)) (a.rotate (delta m y) (π/2)) := by
    rw [he,seam,delta_lift,delta_lift]
    rfl
  have hc : A.chamber z := by
    apply (gaps_positive (a := unitTime) zero_lt_one).mp
    rw [hg]
    exact D.fuse_positive (rotate_positive a hx) (rotate_positive a hy)
  rw [M.schwinger_at hw _ hc,chart,TensorWightman.QFT.Multi.Tilt.sheet,hg]
  exact M.space D hw a u v hx hy

end SpinGap.Pilot.Wightman.Multiplet

namespace SpinGap.Pilot.Wightman.StressTensor
open Profile Tube Multi Fields
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : System d L} (A : StressTensor W)

lemma pair_direct (hw : W.Fixed) (x : Points 2) (h : x 1 ≠ x 0)
    (T : Tilt) (ht : T.project (x 0) < T.project (x 1)) (u v : Args Stress.rank) :
    A.multiplet.schwinger (pairArgs u v) x =
      Fields.euclid (Stress.kernel A.operators) (x 1 - x 0) u v := by
  have hc : T.chamber x := (T.sorted _).mpr
    (Fin.strictMono_iff_lt_succ.mpr (fun i => by fin_cases i; exact ht))
  have eq : T.sheet x = pairGaps unitTime (T.turn (x 1 - x 0)) := by
    rw [TensorWightman.QFT.Multi.Tilt.sheet,map_sub,gaps_as]
    funext i
    fin_cases i <;> rfl
  rw [A.multiplet.schwinger_at hw _ hc,TensorWightman.QFT.Wightman.Multiplet.chart,eq]
  have hu : T.orient (pairArgs u v) = pairArgs (turn T.axis (-T.θ) u) (turn T.axis (-T.θ) v) :=
    two.join_map _ _ _
  rw [hu]
  have hpos : 0 < (T.turn (x 1 - x 0)).1 := by
    rw [map_sub,Prod.fst_sub]
    exact sub_pos.mpr ht
  rw [A.time_agreement hw _ _ (a := unitTime) zero_lt_one hpos]
  have hk := (A.operators.inputs A.tensorial).rotate T.axis T.θ (sub_ne_zero.mpr h)
    (turn T.axis (-T.θ) u) (turn T.axis (-T.θ) v)
  rw [turn_sum,turn_sum,add_neg_cancel,turn_zero,turn_zero] at hk
  exact hk

/-- The order-free section restricts to the earlier stress kernel for
every separated pair, including equal Euclidean times. -/
theorem schwinger_pair (hw : W.Fixed) (x : Points 2) (h : x 1 ≠ x 0)
    (u v : Args Stress.rank) :
    A.multiplet.schwinger (pairArgs u v) x =
      Fields.euclid (Stress.kernel A.operators) (x 1 - x 0) u v := by
  obtain ⟨T,_,_,hi,_⟩ := auxiliary alongX alongX
    (x := x) (by
      intro i j he
      fin_cases i <;> fin_cases j <;> first | rfl | exact (h he).elim | exact (h he.symm).elim)
  rcases lt_or_gt_of_ne (hi.ne (show (0:Fin 2) ≠ 1 by decide)) with ht|ht
  · exact A.pair_direct hw x h T ht u v
  · let p : Perm 2 := Equiv.swap 0 1
    have h₀ : p 0 = 1 := Equiv.swap_apply_left _ _
    have h₁ : p 1 = 0 := Equiv.swap_apply_right _ _
    have hp : pairArgs u v ∘ p = pairArgs v u := by
      funext i
      fin_cases i <;> rfl
    rw [← A.multiplet.schwinger_perm hw _ p,hp,A.swap (sub_ne_zero.mpr h) u v,neg_sub]
    have hh : (x ∘ p) 1 ≠ (x ∘ p) 0 := by simp only [comp_apply,h₁,h₀]; exact h.symm
    have hr : T.project ((x ∘ p) 0) < T.project ((x ∘ p) 1) := by
      simp only [comp_apply,h₁,h₀]
      exact ht
    simpa only [comp_apply,h₁,h₀] using! A.pair_direct hw _ hh T hr v u

end SpinGap.Pilot.Wightman.StressTensor
