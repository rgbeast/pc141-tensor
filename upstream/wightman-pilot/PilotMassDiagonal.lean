module

public import PilotMassMeasure

@[expose] public section

/-! Diagonal real tensor tests with a continuous first leg.
Calibrate the spin-two channel by a transverse shear. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Mass
open Profile Lie
open Flux (Ix)
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {p : Y → Four}
    {T : Y → Lie.Tensor} {f : Four → ℝ}

open Null (U entry)
abbrev Mom := Polarization.Momentum

lemma insert_cont (hp : Measurable p) {r : Four → Four} (hr : Continuous r)
    {B : Y → Four → ℝ} (h : ∀ u, Vanish μ p (fun x => B x u))
    (add : ∀ x u v, B x (u+v) = B x u + B x v)
    (smul : ∀ x (a : ℝ) v, B x (a • v) = a * B x v) :
    Vanish μ p (fun x => B x (r (p x))) := by
  have hv (i : J) := mul_cont hp (h (v i)) (g := fun q => coord i (r q))
    ((coord_smooth i).continuous.comp hr)
  apply ((mul_cont hp (h e) hr.fst).add (((hv 0).add (hv 1)).add (hv 2))).congr
  filter_upwards with x
  conv => rhs; rw [split_four (r (p x)),Fin.sum_univ_three]
  simp only [add,smul]

lemma G_add (q u v w : Four) : G q (u+v) w = G q u w + G q v w := by
  rw [G,G,G,m_add,m_add']
  ring
lemma G_scale (r : ℝ) (q u w : Four) : G q (r • u) w = r * G q u w := by
  rw [G,G,m_scale,m_scale']
  ring
lemma G_add' (q u v w : Four) : G q w (u+v) = G q w u + G q w v := by
  rw [G_swap,G_add,G_swap _ u,G_swap _ v]
lemma G_scale' (r : ℝ) (q u w : Four) : G q w (r • u) = r * G q w u := by
  rw [G_swap,G_scale,G_swap _ u]

lemma Fixed.diagonal (h : Fixed μ p T) (ht : ∀ᵐ x ∂μ, transverse (p x) (T x))
    (hp : Measurable p) {r : Four → Four} (hr : Continuous r) (b : Four) :
    Vanish μ p (fun x => Mass.polynomial (p x) (T x) (r (p x)) b (r (p x)) b) := by
  refine insert_cont hp hr
    (B := fun x u => Mass.polynomial (p x) (T x) u b (r (p x)) b) ?_ ?_ ?_
  · intro u
    refine insert_cont hp hr
      (B := fun x v => Mass.polynomial (p x) (T x) u b v b)
      (fun v => h.polynomial ht u b v b) ?_ ?_
    · intro x a c
      simp only [Mass.polynomial,G_add,G_add',M,map_add,LinearMap.add_apply,inner_add_right]
      ring
    · intro x a c
      simp only [Mass.polynomial,G_scale,G_scale',M,_root_.map_smul,LinearMap.smul_apply,
        real_inner_smul_right]
      ring
  · intro x a c
    simp only [Mass.polynomial,G_add,M,map_add,LinearMap.add_apply,inner_add_left]
    ring
  · intro x a c
    simp only [Mass.polynomial,G_scale,M,_root_.map_smul,LinearMap.smul_apply,real_inner_smul_left]
    ring

def vec (a : Mom) : Four := coords.symm (WithLp.toLp 2 a)
lemma entry_vec (a : Mom) : entry (vec a) = a :=
  congrArg (fun x : H4 => x.ofLp) (coords.apply_symm_apply (WithLp.toLp 2 a))
lemma cont_vec : Continuous vec :=
  coords.symm.continuous.comp (PiLp.continuous_toLp 2 _)

lemma mass_eq (q : Four) : mass q = Polarization.mass2 (KL.lower q) := by
  rw [Polarization.mass2_eq]
  norm_num [mass,mink,Pairing.dot,KL.lower]
  ring
lemma pair_eq (q a : Four) : KL.pairing (KL.lower q) (entry a) = mink q a := by
  simp [KL.pairing,Fin.sum_univ_four,KL.lower,Null.entry_eq,mink,Pairing.dot]
  ring
lemma mink_eq (a b : Four) : KL.mink (entry a) (entry b) = mink a b := by
  norm_num [KL.mink,Fin.sum_univ_four,Polarization.sign,Null.entry_eq,mink,Pairing.dot,
    show (3 : Ix) ≠ 0 by decide,show (2 : Ix) ≠ 0 by decide]
  ring

def pi (q a b : Four) := KL.proj (KL.lower q) (entry a) (entry b)
def coeff (q a b : Four) := KL.coefficient (KL.lower q) (entry a) (entry b)

lemma pi_eq (q a b : Four) :
    pi q a b = mink q a * mink q b / mass q - mink a b := by
  rw [pi,KL.proj,pair_eq,pair_eq,← mass_eq,mink_eq]

lemma pi_G {q : Four} (hq : mass q ≠ 0) (a b : Four) : pi q a b = G q a b / mass q := by
  rw [pi_eq,G,sub_div,mul_div_cancel_left₀ _ hq]

lemma coeff_eq (q a b : Four) :
    coeff q a b = pi q a a * pi q b b / 2 + pi q a b ^ 2 / 6 := rfl

def leg (q : Four) := vec (KL.leg 1 (KL.lower q))
def axis2 := vec (KL.unit 2)
lemma leg_cont : Continuous leg := cont_vec.comp ((KL.leg_cont _).comp KL.lower_continuous)
lemma pi_shear (q : Four) : pi q (leg q) axis2 = 0 := by
  rw [pi,leg,axis2,entry_vec,entry_vec]
  exact KL.proj_off _ _ _ (by decide) (by decide) (by decide)
lemma coeff_shear {q : Four} (hq : 0 < mass q) : 0 < coeff q (leg q) axis2 := by
  rw [coeff,leg,axis2,entry_vec,entry_vec]
  rw [mass_eq] at hq
  exact KL.coefficient_pos _ hq

open Pairing (dot)
lemma dot_sq (x : Space3) : 0 ≤ dot x x := by
  simp only [dot,← sq]
  positivity

lemma G_eq (q a : Four) :
    let y := q.1 • a.2 - a.1 • q.2
    q.1^2 * G q a a = mass q * dot y y + (dot q.2 y)^2 := by
  dsimp
  simp only [G,mass,mink,sub_eq_add_neg,dot_add',dot_neg'',dot_scale']
  rw [dot_swap (_ + _) a.2,dot_swap (_ + _) q.2]
  simp only [dot_add',dot_neg'',dot_scale']
  rw [dot_swap a.2 q.2]
  ring

lemma pi_nonneg {q : Four} (hq : 0 < mass q) (a : Four) : 0 ≤ pi q a a := by
  rw [pi_G hq.ne']
  refine div_nonneg ?_ hq.le
  have ht : 0 < q.1^2 := by
    rw [mass,mink] at hq
    nlinarith [dot_sq q.2]
  apply nonneg_of_mul_nonneg_right _ ht
  rw [G_eq]
  exact add_nonneg (mul_nonneg hq.le (dot_sq _)) (sq_nonneg _)

lemma coeff_nonneg {q : Four} (hq : 0 < mass q) (a b : Four) : 0 ≤ coeff q a b := by
  rw [coeff_eq]
  have ha := pi_nonneg hq a
  have hb := pi_nonneg hq b
  positivity

def pre (q a b : Four) := 3 * G q a a * G q b b + G q a b ^ 2
def base (q : Four) := pre q (leg q) axis2
def factor (q : Four) := 30 * mass q ^ 3 * base q ^ 2

lemma G_pi {q : Four} (h : mass q ≠ 0) (a b : Four) : G q a b = mass q * pi q a b := by
  rw [pi_G h,mul_div_cancel₀ _ h]
lemma pre_eq {q : Four} (h : mass q ≠ 0) (a b : Four) :
    pre q a b = 6 * mass q^2 * coeff q a b := by
  rw [pre,coeff_eq,G_pi h,G_pi h,G_pi h]
  ring
lemma factor_pos {q : Four} (hq : 0 < mass q) : 0 < factor q := by
  rw [factor,base,pre_eq hq.ne']
  have hc := coeff_shear hq
  positivity

lemma mink_cont {a b : Four → Four} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun q => mink (a q) (b q)) := by
  unfold mink Pairing.dot
  fun_prop

lemma G_cont {a b : Four → Four} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun q => G q (a q) (b q)) :=
  ((mink_cont continuous_id ha).mul (mink_cont continuous_id hb)).sub
    (smooth_mass.continuous.mul (mink_cont ha hb))

lemma pre_cont {a : Four → Four} (ha : Continuous a) (b : Four) :
    Continuous (fun q => pre q (a q) b) :=
  ((continuous_const.mul (G_cont ha ha)).mul (G_cont continuous_const continuous_const)).add
    ((G_cont ha continuous_const).pow _)

lemma base_cont : Continuous base := pre_cont leg_cont _
lemma factor_cont : Continuous factor :=
  (continuous_const.mul (smooth_mass.continuous.pow _)).mul (base_cont.pow _)

lemma pi_meas {a b : Four → Four} (ha : Continuous a) (hb : Continuous b) :
    Measurable (fun q => pi q (a q) (b q)) := by
  simp_rw [pi_eq]
  exact (((mink_cont continuous_id ha).measurable.mul (mink_cont continuous_id hb).measurable).div
    smooth_mass.continuous.measurable).sub (mink_cont ha hb).measurable

lemma coeff_meas {a : Four → Four} (ha : Continuous a) (b : Four) :
    Measurable (fun q => coeff q (a q) b) := by
  simp_rw [coeff_eq]
  exact (((pi_meas ha ha).mul (pi_meas continuous_const continuous_const)).div_const 2).add
    (((pi_meas ha continuous_const).pow_const 2).div_const 6)

def scalar (t : Lie.Tensor) := ‖trace t‖^2 / 9
def spin (q : Four) (t : Lie.Tensor) := ‖t (leg q) axis2‖^2 / coeff q (leg q) axis2
def prediction (q : Four) (t : Lie.Tensor) (a b : Four) :=
  pi q a b ^ 2 * scalar t + coeff q a b * spin q t

lemma reduced_diag {q : Four} (hq : mass q ≠ 0) (t : Lie.Tensor) (a b : Four) :
    polynomial q t a b a b = 30 * mass q ^ 2 * (‖t a b‖^2 - pi q a b ^ 2 * scalar t) +
      pre q a b * (tr2 t / 3 - mix2 t) := by
  rw [diagonal,scalar,← tr2_eq,pre,G_pi hq a b]
  ring

lemma calibrated {q : Four} (h : mass q ≠ 0) (hc : base q ≠ 0)
    (t : Lie.Tensor) (a b : Four) :
    base q * (coeff q a b * spin q t) = pre q a b * ‖t (leg q) axis2‖^2 := by
  rw [base,pre_eq h] at hc
  have ne := right_ne_zero_of_mul hc
  rw [base,pre_eq h,pre_eq h,spin]
  field_simp

lemma clear (q : Four) (t : Lie.Tensor) (a b : Four) :
    mass q * base q * (base q * polynomial q t a b a b -
      pre q a b * polynomial q t (leg q) axis2 (leg q) axis2) =
    factor q * (‖t a b‖^2 - prediction q t a b) := by
  by_cases h : mass q = 0
  · simp [h,factor]
  by_cases hc : base q = 0
  · simp [hc,factor]
  rw [factor,prediction,reduced_diag h,reduced_diag h,pi_shear]
  change mass q * base q * (base q * _ -
    pre q a b * (30 * _ * _ + base q * _)) = _
  linear_combination 30 * mass q ^ 3 * base q * calibrated h hc t a b

theorem Fixed.prediction (h : Fixed μ p T) (ht : ∀ᵐ x ∂μ, transverse (p x) (T x))
    (hp : Measurable p) {r : Four → Four} (hr : Continuous r) (b : Four) :
    Vanish μ p (fun x => factor (p x) *
       (‖T x (r (p x)) b‖^2 - Mass.prediction (p x) (T x) (r (p x)) b)) := by
  have hu := mul_cont hp (h.diagonal ht hp hr b) base_cont
  have hv := mul_cont hp (h.diagonal ht hp leg_cont axis2) (pre_cont hr b)
  apply (mul_cont hp (vsub hu hv) (smooth_mass.continuous.mul base_cont)).congr
  filter_upwards with x
  exact clear _ _ _ _

end SpinGap.Pilot.Mass
