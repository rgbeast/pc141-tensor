module

public import ChargeIntegral

@[expose] public section

/-! A common strip of holomorphy for all real times and both orders
of a stress insertion. The two signed momentum transfers produce the
same complex time coordinate. -/
open MeasureTheory Set Filter Topology Function
open scoped Real RealInnerProductSpace
noncomputable section
namespace SpinGap.Pilot.ChargeBoundary
open Profile Tube Residual Tensor Pairing
variable {n : ℕ}

def depth (before : Bool) (z : ℂ) := if before then -z.im else z.im

def base (i : Fin n) (before : Bool) (A : Form (Points n)) (x : Space3) :=
  full i before A 0 (coords (0,x))

def slope (i : Fin n) (before : Bool) := full i before 0 0 (coords (1,0))

lemma base_cont (i : Fin n) (before : Bool) (A : Form (Points n)) :
    Continuous (base i before A) := by
  let m := wave (offset i before) (sign before) (waves (frequency false))
  let g := (ContinuousLinearMap.compL ℝ (Points (n+1)) (Points n × P1) ℂ).flip
    (extract i.succ).toContinuousLinearMap
  exact g.continuous.comp (continuous_const.add (m.continuous.comp
    (coords.continuous.comp (continuous_const.prodMk continuous_id))))

lemma real_wave (t : ℝ) (x : Space3) (p : P1) :
    waves (frequency false) (coords (t,x)) p =
      ((t * (p 0).1 + dot x (p 0).2 : ℝ) : ℂ) * Complex.I := by
  rw [waves_apply,event_inner,event,ite_eq_right (by decide),coords.symm_apply_apply]

lemma combine (z : ℂ) (x y p : ℝ) :
    (-(z.im : ℂ)) * (↑x - ↑y) + (↑(z.re * (x-y) + p) : ℂ) * Complex.I =
      ↑p * Complex.I + z * ((↑x - ↑y) * Complex.I) := by
  apply Complex.ext <;> simp
  ring

lemma short_line (i : Fin n) (before : Bool) (A : Form (Points n)) (x : Space3)
    (z : ℂ) (p : Points n × P1) :
    short i before A (depth before z) (coords (z.re,x)) p =
      short i before A 0 (coords (0,x)) p +
        z * short i before 0 0 (coords (1,0)) p := by
  have h0 (v : Space3) : dot 0 v = 0 := by simp [dot]
  simp only [short,add_apply,thermal,wave_apply,real_wave,
    zero_apply,zero_mul,one_mul,h0,zero_add,add_zero,Complex.ofReal_zero]
  cases before
  · rw [after_momentum]
    simp only [depth,Bool.false_eq_true,↓reduceIte,Pi.sub_apply,Prod.fst_sub]
    rw [add_assoc,add_assoc]
    congr 1
    apply Complex.ext <;> simp <;> ring
  · rw [before_momentum]
    simp only [depth,↓reduceIte,Pi.sub_apply,Prod.fst_sub,Complex.ofReal_neg,Complex.ofReal_sub]
    rw [add_assoc,add_assoc]
    exact congrArg (A p.1 + ·) (combine z _ _ _)

lemma full_line (i : Fin n) (before : Bool) (A : Form (Points n)) (x : Space3) (z : ℂ) :
    full i before A (depth before z) (coords (z.re,x)) =
      line (base i before A x) (slope i before) z := by
  ext1 p
  exact short_line i before A x z (extract i.succ p)

end SpinGap.Pilot.ChargeBoundary
