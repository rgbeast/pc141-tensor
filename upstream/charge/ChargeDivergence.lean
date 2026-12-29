module

public import ChargeStrip

@[expose] public section

/-! Conservation at a specified position of an arbitrary Wightman word. -/
open MeasureTheory Set Filter Topology Function
open scoped Real InnerProductSpace
noncomputable section
namespace SpinGap.Pilot.ChargeBoundary
open Profile Tube Residual Tensor Lists Modulation Wightman Wightman.System
open TensorWightman.QFT.Wightman.System (smear)
open Flux (Ix)
open Corr (SpaceTest)
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {d : Last.Data E} {F : System d L}

lemma conserved_word (A : StressTensor F) (a : Fin n → L) (k : Fin n)
    (f : Fin n → SpaceTest) (φ : SpaceTest) (j : Ix) :
    (∑ c : Ix, (Polarization.sign c : ℂ) • F.letters (update a k (A.T c j))
      (update f k (partialLast c φ))) = 0 := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    cases k using Fin.cases with
    | zero =>
      simp only [F.cons,update_self,Fin.tail_update_zero]
      exact A.divergence j φ _
    | succ k =>
      simp only [F.cons,Fin.tail_update_succ,update_of_ne (Fin.succ_ne_zero k).symm,
        ← _root_.map_smul,← map_sum,ih,map_zero]

lemma conserved_matrix (A : StressTensor F) (a : Fin n → L) (k : Fin n)
    (g : Fin n → Test) (j : Ix) :
    (∑ c : Ix, (Polarization.sign c : ℂ) • F.expected (update a k (A.T c j))
      (elementary (update g k (Source.times c (g k))))) = 0 := by
  have ht := conserved_word A a k (smear ∘ g) (smear (g k)) j
  have hm (c : Ix) : partialLast c (smear (g k)) =
      (-Complex.I) • smear (Source.times c (g k)) := by
    rw [smear,ContinuousLinearMap.comp_apply,← adapt_derivative,momentum_derivative,
      _root_.map_smul]
    rfl
  have he (c : Ix) : update (smear ∘ g) k (partialLast c (smear (g k))) =
      smear ∘ update g k ((-Complex.I) • Source.times c (g k)) := by
    funext i
    by_cases hi : i = k
    · subst i
      rw [hm,update_self,comp_apply,update_self,_root_.map_smul]
    · simp only [update_of_ne hi,comp_apply]
  have hs (f : Test) (c : ℂ) :
      elementary (update g k (c • f)) = c • elementary (update g k f) := by
    apply SchwartzMap.ext
    intro p
    simp only [smul_apply,elem_eval,smul_eq_mul]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase _ (fun i => update g k f i (fieldMom i p)) (Finset.mem_univ k),
      update_self,update_self,smul_apply,smul_eq_mul,mul_assoc]
    congr 2
    apply Finset.prod_congr rfl
    intro i hi
    rw [update_of_ne (Finset.mem_erase.mp hi).1,update_of_ne (Finset.mem_erase.mp hi).1]
  have h := congrArg (fun v : F.domain => ⟪d.o.Ω,(v : E)⟫_ℂ) ht
  simp only [he,Submodule.coe_sum,Submodule.coe_smul_of_tower,inner_sum,
    inner_smul_right,Submodule.coe_zero,inner_zero_right] at h
  have h' : (∑ c : Ix, (Polarization.sign c : ℂ) • F.expected (update a k (A.T c j))
      (elementary (update g k ((-Complex.I) • Source.times c (g k))))) = 0 := by
    simp only [expected_matrix,smul_eq_mul,matrix]
    exact h
  simp only [hs,_root_.map_smul,smul_comm (↑(Polarization.sign _) : ℂ)
    (-Complex.I),← Finset.smul_sum] at h'
  exact (smul_eq_zero.mp h').resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)

end SpinGap.Pilot.ChargeBoundary
