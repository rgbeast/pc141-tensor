module

public import PilotMassFixed

@[expose] public section

/-! Contract the stabilizer identity. No use is made of a rest-frame
density or of absolute continuity with respect to momentum volume. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Mass
open Profile Lie
open Flux (Ix)
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {p : Y → Four}
    {T : Y → Lie.Tensor} {f : Four → ℝ}

open Null (U)
variable {t : Lie.Tensor} {q : Four}

def tr (t : Lie.Tensor) (a b : Four) := ∑ i, eps i * M t (U i) (U i) a b
def mix (t : Lie.Tensor) (a b : Four) := ∑ i, eps i * M t (U i) a (U i) b
def tr2 (t : Lie.Tensor) := ∑ i, eps i * tr t (U i) (U i)
def mix2 (t : Lie.Tensor) := ∑ i, eps i * mix t (U i) (U i)

lemma M_left (ht : transverse q t) (a b c d : Four) : M t a b c d = M t b a c d := by
  rw [M,M,ht.1 a b]
lemma M_right (ht : transverse q t) (a b c d : Four) : M t a b c d = M t a b d c := by
  rw [M,M,ht.1 c d]
lemma M_swap (t : Lie.Tensor) (a b c d : Four) : M t a b c d = M t c d a b := real_inner_comm _ _
lemma mix_swap (t : Lie.Tensor) (a b : Four) : mix t a b = mix t b a := by
  exact Finset.sum_congr rfl fun i _ => congrArg _ (M_swap t (U i) a (U i) b)

lemma collapse_first (ht : transverse q t) (a b c d : Four) :
    ∑ i, eps i * G q (U i) a * M t (U i) b c d = mass q * M t a b c d := by
  have e := congrArg (fun z => M t z b c d) (collapse q a)
  simp only [M,map_sum,LinearMap.sum_apply,sum_inner,_root_.map_smul,
    LinearMap.smul_apply,real_inner_smul_left,map_sub,LinearMap.sub_apply,ht.2,smul_zero,sub_zero] at e
  exact e

def step (q : Four) (t : Lie.Tensor) (a b c d : Four) :=
  3 * mass q * M t a b c d + mass q * M t c b a d + mass q * M t d b c a -
  G q a b * tr t c d - G q a c * mix t b d - G q a d * mix t b c

lemma contraction (ht : transverse q t) (a b c d : Four) :
    ∑ i, eps i * diff q t (U i) a (U i) b c d = step q t a b c d := by
  have h := show mass q * M t a b c d = mass q * M t b a c d by rw [M_left ht]
  conv => rhs; rw [← sub_add_cancel (step q t a b c d) (mass q * M t a b c d)]; rhs; rw [h]
  rw [step,← contracted,← collapse_first ht c,← collapse_first ht d,← collapse_first ht a,
    ← collapse_first ht b,tr,mix,mix]
  simp only [Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [diff,G_swap q a (U i),M_right ht (U i) b c (U i)]
  ring

def Fixed (μ : Measure Y) (p : Y → Four) (T : Y → Lie.Tensor) :=
  ∀ a b c d, Vanish μ p (fun x => step (p x) (T x) a b c d)

lemma fixed (h : Regular μ p T) (hb : ∀ i, Lie.Inf μ p T (K i))
    (ht : ∀ᵐ x ∂μ, transverse (p x) (T x)) : Fixed μ p T := by
  intro a b c d
  apply (vanish_sum fun i => weak h hb ht (U i) a (U i) b c d).congr
  filter_upwards [ht] with x hx
  exact contraction hx _ _ _ _

lemma collapse_tr (ht : transverse q t) (a b : Four) :
    ∑ i, eps i * G q (U i) a * tr t (U i) b = mass q * tr t a b := by
  simp only [tr,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [M_swap t (U j) (U j)]
  rw [mul_left_comm,← collapse_first ht]
  simp only [Finset.mul_sum,mul_left_comm,mul_assoc,mul_comm]

lemma collapse_mix (ht : transverse q t) (a b : Four) :
    ∑ i, eps i * G q (U i) a * mix t (U i) b = mass q * mix t a b := by
  simp only [mix,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [M_left ht (U j)]
  rw [mul_left_comm,← collapse_first ht]
  simp only [Finset.mul_sum,mul_left_comm,mul_assoc,mul_comm]

lemma step_tr (ht : transverse q t) (a b : Four) :
    ∑ i, eps i * step q t a b (U i) (U i) = 3 * mass q * tr t a b - G q a b * tr2 t := by
  have he := sub_self (2 * (mass q * mix t a b))
  conv => rhs; rw [← add_zero (3 * _ * _ - _),← he]; rhs; rhs; rw [← collapse_mix ht]
  rw [tr2,tr,mix]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [step,G_swap q a (U i),M_swap t a b (U i) (U i),M_right ht (U i) b a (U i),
    M_swap t (U i) b (U i) a,mix_swap t b (U i)]
  ring

lemma step_mix (ht : transverse q t) (a c : Four) :
    ∑ i, eps i * step q t a (U i) c (U i) = 3 * mass q * mix t a c - G q a c * mix2 t := by
  have he := sub_self (mass q * mix t a c + mass q * tr t a c)
  conv => rhs; rw [← add_zero (3 * _ * _ - _),← he]; rhs; rhs; rw [← collapse_mix ht,← collapse_tr ht]
  rw [mix2,mix,tr]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [step,G_swap q a (U i),M_left ht a (U i),M_right ht (U i) a c (U i),
    M_left ht c (U i),M_right ht (U i) c a (U i),M_swap t (U i) c (U i) a,
    M_right ht (U i) (U i) c a]
  have hh : tr t c (U i) = tr t (U i) c :=
    Finset.sum_congr rfl fun j _ => congrArg _ (M_right ht (U j) (U j) c (U i))
  rw [hh]
  ring

lemma Fixed.tr_eq (h : Fixed μ p T) (ht : ∀ᵐ x ∂μ, transverse (p x) (T x)) (a b : Four) :
    Vanish μ p (fun x => 3 * mass (p x) * tr (T x) a b - G (p x) a b * tr2 (T x)) := by
  apply (vanish_sum fun i => h a b (U i) (U i)).congr
  filter_upwards [ht] with x hx
  exact step_tr hx _ _

lemma Fixed.mix_eq (h : Fixed μ p T) (ht : ∀ᵐ x ∂μ, transverse (p x) (T x)) (a b : Four) :
    Vanish μ p (fun x => 3 * mass (p x) * mix (T x) a b - G (p x) a b * mix2 (T x)) := by
  apply (vanish_sum fun i => h a (U i) b (U i)).congr
  filter_upwards [ht] with x hx
  exact step_mix hx _ _

def reduced (q : Four) (t : Lie.Tensor) (a b c d : Four) :=
  3 * (mass q)^2 * (3 * M t a b c d + M t a c b d + M t a d b c) -
  G q a b * G q c d * tr2 t - (G q a c * G q b d + G q a d * G q b c) * mix2 t

lemma Fixed.reduced (h : Fixed μ p T) (ht : ∀ᵐ x ∂μ, transverse (p x) (T x)) (a b c d : Four) :
    Vanish μ p (fun x => Mass.reduced (p x) (T x) a b c d) := by
  have he := (h a b c d).mul (g := fun z => 3 * mass z) (contDiff_const.mul smooth_mass)
  apply (((he.add ((h.tr_eq ht c d).mul (smooth_G a b))).add
    ((h.mix_eq ht b d).mul (smooth_G a c))).add ((h.mix_eq ht b c).mul (smooth_G a d))).congr
  filter_upwards [ht] with x hx
  rw [step,Mass.reduced,M_swap _ c b a d,M_right hx a d c b,M_swap _ d b c a,
      M_left hx c a d b,M_right hx a c d b]
  ring

def polynomial (q : Four) (t : Lie.Tensor) (a b c d : Four) :=
  30 * (mass q)^2 * M t a b c d -
  (4 * G q a b * G q c d - G q a c * G q b d - G q a d * G q b c) * tr2 t -
  (3 * G q a c * G q b d + 3 * G q a d * G q b c - 2 * G q a b * G q c d) * mix2 t

lemma Fixed.polynomial (h : Fixed μ p T) (ht : ∀ᵐ x ∂μ, transverse (p x) (T x))
    (a b c d : Four) :
    Vanish μ p (fun x => Mass.polynomial (p x) (T x) a b c d) := by
  have he := (h.reduced ht a b c d).mul (g := fun _ => 4) contDiff_const
  apply (vsub (vsub he (h.reduced ht a c b d)) (h.reduced ht a d b c)).congr
  filter_upwards [ht] with x hx
  simp only [Mass.reduced,Mass.polynomial]
  rw [M_right hx a d c b,M_right hx a c d b,M_right hx a b d c,
    G_swap _ c b,G_swap _ d b,G_swap _ d c]
  ring

lemma diagonal (q : Four) (t : Lie.Tensor) (a b : Four) :
    polynomial q t a b a b = 30 * (mass q)^2 * ‖t a b‖^2 -
      (3 * (G q a b)^2 - G q a a * G q b b) * tr2 t -
      (3 * G q a a * G q b b + (G q a b)^2) * mix2 t := by
  rw [polynomial,M,real_inner_self_eq_norm_sq,G_swap q b a]
  ring

def trace (t : Lie.Tensor) := ∑ i, eps i • t (U i) (U i)
lemma tr2_eq (t : Lie.Tensor) : tr2 t = ‖trace t‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [trace,inner_sum,sum_inner,real_inner_smul_left,real_inner_smul_right,tr2,tr,M,
    Finset.mul_sum]

end SpinGap.Pilot.Mass
