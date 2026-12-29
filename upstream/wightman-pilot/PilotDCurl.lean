module

public import PilotDPair

@[expose] public section

/-! Identify the differentiated Euclidean correlator with the semigroup
correlator. Both come from exactly the same original field operators. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Curl
open Profile
open Tensor (I2 Block)
open Lie (e v)
open Stress (label idx block)
open Corr (down)
variable {q : Four} {τ : ℝ}

open Stress (D System kernel)
open Corr (onMom oneTest)
open Full (shear)
open Source (times)
open Modulation (Test)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {s : Spectral E} (O : System s)

def shifted (r : ℝ) := onMom (oneTest (r+1,0))
def state (r : ℝ) := D O 1 2 (times 0 (shifted r)) - D O 0 2 (times 1 (shifted r))

lemma shift_eq (h : 0 ≤ τ) {p : Four} (hp : p ∈ cone) :
    shifted τ p = ↑(Real.exp (-((τ+1)*p.1))) := by
  rw [shifted,Corr.onMom_apply,on_time (by linarith) hp]

lemma leg_time (p : Four) : (-1 : ℂ) * form e (down p) = ↑(KL.lower p 0) := by
  rw [form_e,neg_one_mul,neg_neg]
  rfl

lemma leg_space (p : Four) : (-Complex.I) * form axis1 (down p) = ↑(KL.lower p 1) := by
  rw [form_axis,← mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul]

lemma two_shifts (t x : ℝ) : Real.exp (-((t+2)*x)) =
    Real.exp (-x) * Real.exp (-((t+1)*x)) := by
  rw [← Real.exp_add]
  congr 1
  ring

lemma pair (hτ : 0 ≤ τ) (a b : Flux.Ix) {i j : Flux.Ix}
    {u v : Four} {c d : ℂ}
    (hu : ∀ p, c * form u (down p) = ↑(KL.lower p i))
    (hv : ∀ p, d * form v (down p) = ↑(KL.lower p j)) :
    ⟪D O a 2 (times i Pilot.heat),D O b 2 (times j (shifted τ))⟫_ℂ =
      c * d * kernel O (label a 2) (label b 2) (test u v (τ+2,0)) := by
  rw [← smul_eq_mul,← _root_.map_smul]
  symm
  apply O.vectors.kernel_pair
  intro p hp
  rw [smul_apply,smul_eq_mul,test,Joint.mult_apply,Joint.mult_apply,
    Source.times_apply,Source.times_apply,Pilot.heat_value hp,shift_eq hτ hp,
    on_time (by linarith) hp,two_shifts,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,
    Complex.ofReal_mul,← hu p,← hv p]
  ring

theorem integral (hτ : 0 ≤ τ) :
    observable (kernel O) (τ+2,0) = ⟪shear O,state O τ⟫_ℂ := by
  rw [obs_section (q := (τ+2,0)) _ (by change 0 < τ+2; linarith),state,shear,
    inner_sub_left,inner_sub_right,inner_sub_right,
    pair O hτ 1 1 leg_time leg_time,pair O hτ 1 0 leg_time leg_space,
    pair O hτ 0 1 leg_space leg_time,pair O hτ 0 0 leg_space leg_space]
  simp only [neg_mul_neg,Complex.I_mul_I,one_mul,mul_one,neg_one_mul]
  ring

open Null (F A)
open Diagonal (Resolution)
lemma shifted_value (hτ : 0 ≤ τ) {p : Four} (hp : p ∈ cone) (i : Flux.Ix) :
    times i (shifted τ) p =
      Resolution.heat 0 τ p.1 • times i Pilot.heat p := by
  rw [Source.times_apply,Source.times_apply,Pilot.heat_value hp,shift_eq hτ hp,Resolution.heat,
    max_eq_left hτ,max_eq_right hp.1,Complex.real_smul,← mul_assoc,← Complex.ofReal_mul (Real.exp (-(τ*p.1))) (Real.exp (-p.1)),
    ← Real.exp_add]
  rw [show -((τ+1)*p.1) = -(τ*p.1) + -p.1 by ring]

variable (h : O.Tensorial) (hs : Stress.symmetric O) (hc : Stress.conserved O)

lemma evolve (hτ : 0 ≤ τ) (i j : Flux.Ix) :
    (Stress.fromOperators O h hs hc).R.U 0 τ (D O j 2 (times i Pilot.heat)) =
      D O j 2 (times i (shifted τ)) := by
  let R := (Stress.fromOperators O h hs hc).R
  have he := R.eval _ (Resolution.heat_ok (D := 0) le_rfl τ) (D O j 2 (times i Pilot.heat))
  have hd := O.momentum_cov (label j 2)
  apply (F s).inject
  filter_upwards [he,(F s).value s.coefficients s.positive hd (times i Pilot.heat),
    (F s).value s.coefficients s.positive hd (times i (shifted τ)),
    (F s).supported closed_cone.measurableSet s.positive] with x hx ha hb hp
  change R.ψ (R.mult _ _) x = _
  rw [hx]
  change Resolution.heat 0 τ ((F s).momentum x).1 • (F s).ψ (D O j 2 (times i Pilot.heat)) x = _
  rw [D,ha,hb,shifted_value hτ hp,smul_mul_assoc]

theorem evolution (hτ : 0 ≤ τ) :
    (Stress.fromOperators O h hs hc).R.U 0 τ (shear O) = state O τ := by
  rw [shear,state,map_sub,evolve O h hs hc hτ,evolve O h hs hc hτ]

/-- No phase or unproved factor is left in the Euclidean observable. -/
theorem identification (hτ : 0 ≤ τ) :
    observable (kernel O) (τ+2,0) =
      ⟪shear O,(Stress.fromOperators O h hs hc).R.U 0 τ (shear O)⟫_ℂ := by
  rw [evolution O h hs hc hτ,integral O hτ]

end SpinGap.Pilot.Curl
