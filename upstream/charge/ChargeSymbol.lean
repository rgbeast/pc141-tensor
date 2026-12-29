module

public import ChargeDivergence

@[expose] public section

/-! The signed Fourier divergence for both insertion orders, on arbitrary
Schwartz tests in all gap momenta. -/
open MeasureTheory Set Filter Topology Function
open scoped Real InnerProductSpace
noncomputable section
namespace SpinGap.Pilot.ChargeBoundary
open TensorWightman.QFT.Wightman.System renaming flip → flipTest, flip_flip → flipTest_involutive
open Profile Tube Residual Tensor Lists Modulation Wightman Wightman.System
open TensorWightman.QFT.Wightman.System (lower)
open Flux (Ix)
variable {n : ℕ}

def jet (i : Fin n) (before : Bool) (c : Ix) :=
  full i before 0 0 (coords (Null.U c))

lemma jet_time (i : Fin n) (before : Bool) : jet i before 0 = slope i before := rfl

lemma jet_flip (i : Fin n) (before : Bool) (c : Ix) (p : Points (n+1)) :
    jet i before c (lower (n+1) p) =
      (↑(KL.lower (fieldMom (slot i before) p) c) : ℂ) * Complex.I := by
  simp only [jet,full,ContinuousLinearMap.comp_apply,short,add_apply,
    thermal,zero_apply,Complex.ofReal_zero,zero_mul,zero_add,
    wave_apply,waves_apply]
  rw [show (extract i.succ).toContinuousLinearMap (lower (n+1) p) =
    extract i.succ (lower (n+1) p) from rfl,stress_momentum]
  let q := fieldMom (slot i before) p
  have ht := component c (Corr.freq q)
  rw [Corr.freq.symm_apply_apply,real_inner_comm] at ht
  rw [← ht]
  rfl

lemma differentiated (i : Fin n) (before : Bool) (c : Ix) (g : Fin (n+1) → Test) :
    flipTest _ (Joint.mult (jet i before c) (flipTest _ (elementary g))) =
      Complex.I • elementary (update g (slot i before)
        (Source.times c (g (slot i before)))) := by
  let k := slot i before
  apply SchwartzMap.ext
  intro p
  change Joint.mult (jet i before c) (flipTest _ (elementary g)) (lower _ p) = _
  rw [Joint.mult_apply,jet_flip]
  change flipTest _ (flipTest _ (elementary g)) p * _ = _
  rw [flipTest_involutive,smul_apply,smul_eq_mul,elem_eval,elem_eval,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase _ (fun j => update g k (Source.times c (g k)) j (fieldMom j p))
      (Finset.mem_univ k)]
  have he : (∏ j ∈ Finset.univ.erase k, update g k (Source.times c (g k)) j (fieldMom j p)) =
      ∏ j ∈ Finset.univ.erase k, g j (fieldMom j p) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [update_of_ne (Finset.mem_erase.mp hj).1]
  rw [he,update_self,Source.times_apply]
  dsimp only [k]
  ring

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {d : Last.Data E} {F : System d L}

lemma from_flipped (D : Dist n) (h : (D.comp (flipTest n)).comp (push n) = 0)
    (f : RawTest n) : D f = 0 := by
  have hh := congrArg (fun W : Dist n => W (Lists.pull n (flipTest n f))) h
  simp only [ContinuousLinearMap.comp_apply,push_pull,flipTest_involutive,
    zero_apply] at hh
  exact hh

lemma symbol_word (A : StressTensor F) (a : Fin (n+1) → L) (j : Ix) (i : Fin n)
    (before : Bool) (f : RawTest (n+1)) :
    (∑ c : Ix, (Polarization.sign c : ℂ) •
      F.scalar (update a (slot i before) (A.T c j)) (Joint.mult (jet i before c) f)) = 0 := by
  let D : Dist (n+1) := ∑ c : Ix, (Polarization.sign c : ℂ) •
    Joint.partialD (jet i before c) (F.scalar (update a (slot i before) (A.T c j)))
  have ht (u : RawTest (n+1)) : D u =
      ∑ c : Ix, (Polarization.sign c : ℂ) •
        F.scalar (update a (slot i before) (A.T c j)) (Joint.mult (jet i before c) u) := by
    simp only [D,sum_apply,smul_apply,
      Joint.partialD,ContinuousLinearMap.comp_apply]
  have hz : (D.comp (flipTest _)).comp (push _) = 0 := by
    apply simple_zero
    intro g
    change D (flipTest _ (elementary g)) = 0
    rw [ht]
    simp only [scalar_eq,differentiated,_root_.map_smul,
      smul_comm (↑(Polarization.sign _) : ℂ) Complex.I,← Finset.smul_sum,
      conserved_matrix,smul_zero]
  rw [← ht]
  exact from_flipped D hz f

end SpinGap.Pilot.ChargeBoundary
