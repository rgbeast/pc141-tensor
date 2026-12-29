module

public import MultiAverageCurl

@[expose] public section

/-! Identify the adjacencies and every internal exponential with the prescribed Fourier convention. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Multi
open Profile Tube
open Reduction (Adjacent)
open TensorWightman.QFT.Wightman.System (lower)
open Lists (Cut)

def adjacent (u v : Four) (t : ℝ) : Adjacent := ⟨u.1,v.1,t,u.2,v.2⟩

lemma adjacent_factor (s : ℝ) (u v q p r : Four) :
    (adjacent u v q.1).factor s q.2 (r,p) =
      Complex.exp (headEnergy s u v q p r) := by
  rw [Adjacent.factor,Complex.real_smul,Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  have h : conj (2 : ℂ) = 2 := by rw [show (2 : ℂ) = 1+1 by norm_num,map_add,map_one]
  simp [headEnergy,fromLeftGap,fromRightGap,freq_formula,Pairing.dot,adjacent,h]
  ring

variable {n m l : ℕ} (D : Cut n m l)

def orderedGaps (x : Points n) (y : Points m) := D.join x (lower m y)

def planeFactor (x p : Four) := Complex.exp (Intervals.exponent x.1 x.2 p)

lemma plane_left (x p : Four) : planeFactor x p = conj (Complex.exp (freq x p)) := by
  rw [planeFactor,← Complex.exp_conj]
  congr 1
  change ↑(-(x.1*p.1)) + Complex.I * ↑(Pairing.dot p.2 x.2) = _
  simp [freq_formula,sub_eq_add_neg]

lemma internal_factor (x p : Points n) (y q : Points m) :
    (∏ k, planeFactor (orderedGaps D x y k) (D.join p q k)) =
      Complex.exp (energyPair x y (p,q)) := by
  rw [orderedGaps,prod_join D planeFactor,pair_eval,Complex.exp_add,Complex.exp_conj,
    side_product,side_product,map_prod]
  simp_rw [plane_left (x _) (p _)]
  rfl

lemma all_factors (s : ℝ) (x : Points (n+1)) (y : Points (m+1))
    (q : Four) (p : Sides (n+1) (m+1)) (z : ℂ) :
    (z * ∏ k, planeFactor (orderedGaps D (Fin.tail x) (Fin.tail y) k) ((arrange D p).2 k)) *
      (adjacent (x 0) (y 0) q.1).factor s q.2 (arrange D p).1 =
      z * Complex.exp (moved s x y q p) := by
  rw [arrange_apply]
  change (z * ∏ k, planeFactor _ (D.join (Fin.tail p.1) (Fin.tail p.2) k)) *
    (adjacent (x 0) (y 0) q.1).factor s q.2 (p.2 0,p.1 0) = _
  rw [internal_factor,adjacent_factor,moved_split,Complex.exp_add]
  ring

end SpinGap.Pilot.Multi
