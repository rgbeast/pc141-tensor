module

public import PilotAgreement

@[expose] public section

/-! Covectors in the source convention and independent exact arithmetic
checks of the sign and normalization choices. -/
-- The original covariance contract writes d.M.action.V. The action
-- returned by the shared motion now has the library type.
namespace TensorWightman.QFT.Action
export SpinGap.Pilot.Action (V)
end TensorWightman.QFT.Action

open MeasureTheory Set Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate Matrix
noncomputable section
namespace SpinGap.Pilot
open Profile
namespace Last.Data
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem contragredient (b : Space3) (p x : H4) :
    ⟪dualBoost b p,x⟫_ℝ = ⟪p,into (B (-b)) x⟫_ℝ := by
  obtain ⟨q,rfl⟩ := pos.surjective x
  rw [pairing,dualBoost,mom.apply_symm_apply,dual_boost,into_apply,pos.symm_apply_apply,pairing]
  rfl

theorem original_law (d : Data E) (b : Space3) (u : E) :
    (d.J.diagonal u).map (dualBoost b) = d.J.diagonal (Action.V d.M.action b u) := by
  have h := congrArg (fun ν : Measure Four => ν.map mom.symm)
    (Action.pushforward d.M.action d.spectral.coefficients b u)
  change (((d.J.diagonal u).map mom).map (boost b)).map mom.symm =
    ((d.J.diagonal (Action.V d.M.action b u)).map mom).map mom.symm at h
  rw [Measure.map_map mom.symm.continuous.measurable (continuous_boost b).measurable,
    Measure.map_map (mom.symm.continuous.comp (continuous_boost b)).measurable
      mom.continuous.measurable,
    Measure.map_map mom.symm.continuous.measurable mom.continuous.measurable] at h
  have hi : (mom.symm ∘ mom) = id := funext fun x => mom.symm_apply_apply x
  rw [hi,Measure.map_id] at h
  exact h
end Last.Data

namespace Check

def b : Space3 := (3/4,0,0)
def p : Four := (2,1,0,0)

lemma gamma : γ b = 5/4 := by
  have he := γ_sq b
  have hp := γ_pos b
  norm_num [b,Pairing.dot] at he
  change γ b ^ 2 = _ at he
  nlinarith

theorem orientation : boost b p = (7/4,-1/4,0,0) ∧
    boost (-b) p = (13/4,11/4,0,0) := by
  simp only [boost,γ_neg,gamma]
  norm_num [Pairing.dot,p,b]

theorem covector :
    Last.Data.dualBoost b (Last.pos (2,-1,0,0)) = Last.pos (7/4,1/4,0,0) := by
  have he : Last.mom (Last.pos (2,-1,0,0)) = p := by
    change ((2,- -1,-0,-0) : Four) = p
    simp [p]
  rw [Last.Data.dualBoost,he,orientation.1]
  change Last.pos (7/4,-(-1/4),-0,-0) = _
  norm_num

theorem inverse_fails :
    boost (-b) p ≠ boost b p ∧ Last.Data.dualBoost b (Last.pos (2,-1,0,0)) ≠
      Last.into (B b) (Last.pos (2,-1,0,0)) := by
  constructor
  · rw [orientation.2,orientation.1]
    norm_num
  · rw [covector,Last.into_apply,Last.pos.symm_apply_apply]
    intro h
    have ht := congrArg Prod.fst (Last.pos.injective h)
    change (7/4 : ℝ) = (boost b (2,-1,0,0)).1 at ht
    rw [boost,gamma] at ht
    norm_num [b,Pairing.dot] at ht

theorem quarter : Corr.quarter alongX p = (1,-2,0,0) := by
  rw [Corr.quarter]
  apply Prod.ext
  · rw [Pair.rotate_time]
    norm_num [p,Tensor.longitudinal,alongX,Pairing.dot]
  · rw [Pair.rotate_space]
    norm_num [p,Tensor.longitudinal,alongX,Pairing.dot]

open Tensor

/-- An asymmetric matrix distinguishes a missing sign from an index swap. -/
def sample : Block := !![1,2;3,4]

theorem entries : act J sample = !![4,-3;-2,1] ∧
    (timeSign * act J sample) 0 0 = -4 ∧
    (spaceSign * act J sample) 0 0 = 4 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp only [act,Matrix.mul_apply,Fin.sum_univ_two,Matrix.transpose_apply] <;>
      norm_num [sample,J]
  · simp only [act,Matrix.mul_apply,Fin.sum_univ_two,Matrix.transpose_apply]
    norm_num [sample,J,timeSign,spaceSign]

theorem wrong_reflection : timeSign * act J sample ≠ act J (timeSign * sample) := by
  intro h
  have he := congrArg (fun K : Block => K 0 0) h
  simp only [act,Matrix.mul_apply,Fin.sum_univ_two,Matrix.transpose_apply] at he
  norm_num [sample,J,timeSign] at he

theorem wick_phase :
    act wick sample = !![-1, 2*Complex.I; 3*Complex.I,4] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [act,Matrix.mul_apply,Fin.sum_univ_two,Matrix.transpose_apply] <;>
    norm_num [sample,wick,Complex.I_mul_I]
  ring

theorem normalization :
    KL.coefficient (KL.lower (2,0)) (KL.unit 1) (KL.unit 2) = 1/2 ∧
    KL.coefficient (KL.lower (2,0)) (KL.leg 1 (KL.lower (2,0))) (KL.unit 2) = 2 := by
  norm_num [KL.coefficient,KL.proj,KL.pairing,KL.mink,KL.lower,KL.leg,KL.unit,
    Polarization.sign,Fin.sum_univ_four,show (2:Fin 4) ≠ 0 by decide,
    show (2:Fin 4) ≠ 1 by decide]

end Check
end SpinGap.Pilot
