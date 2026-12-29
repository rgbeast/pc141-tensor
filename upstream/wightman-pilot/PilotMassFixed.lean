module

public import PilotMassLinear

@[expose] public section

open scoped ContDiff

/-! The infinitesimal little group in weak form. The stabilizer now
depends on momentum, with no division by the invariant mass. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Mass
open Profile Lie
open Flux (Ix)
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {p : Y → Four}
    {T : Y → Lie.Tensor} {f : Four → ℝ}

lemma L_swap (u v : Four) : L u v = - L v u := by simp only [L,neg_sub]

lemma S_add (u v w z q : Four) : S u v (w+z) q = S u v w q + S u v z q := by
  unfold S
  rw [L_swap v (w+z),L_swap v w,L_swap v z]
  simp only [m_add',L_add,add_smul,smul_add,neg_add]
  abel

lemma S_scale (r : ℝ) (u v w q : Four) : S u v (r • w) q = r • S u v w q := by
  unfold S
  rw [L_swap v (r • w),L_swap v w]
  simp only [m_scale',L_scale,smul_smul,smul_add,smul_neg,mul_comm]

lemma insert_p {B : Y → Four → ℝ}
    (h : ∀ u, Vanish μ p (fun x => B x u))
    (add : ∀ x u v, B x (u+v) = B x u + B x v)
    (smul : ∀ x (r : ℝ) v, B x (r • v) = r * B x v) :
    Vanish μ p (fun x => B x (p x)) := by
  have hv (i : J) := Vanish.mul (h (v i)) (coord_smooth i)
  apply ((Vanish.mul (h e) (g := Prod.fst) contDiff_fst).add
    (((hv 0).add (hv 1)).add (hv 2))).congr
  filter_upwards with x
  conv => rhs; rw [split_four (p x),Fin.sum_univ_three]
  simp only [add,smul]

theorem pivot (h : Regular μ p T) (hb : ∀ i, Lie.Inf μ p T (K i)) (u v a b c d : Four) :
    Vanish μ p (fun x => act T (S u v (p x) (p x)) a b c d x) := by
  refine insert_p (B := fun x w => act T (S u v w (p x)) a b c d x)
    (fun w => fix h hb u v w a b c d) ?_ ?_
  · intro x i j
    simp only [S_add,act_add]
  · intro x r w
    simp only [S_scale,act_scale]

def mass (q : Four) := mink q q
def G (q u v : Four) := mink q u * mink q v - mass q * mink u v
lemma G_swap (q u v : Four) : G q u v = G q v u := by
  rw [G,G,mul_comm (mink q u),m_comm u v]

lemma smooth_mass : ContDiff ℝ ∞ mass := by
  unfold mass mink Pairing.dot
  have a : ContDiff ℝ ∞ (fun q : Four => q.2.1) := contDiff_snd.fst
  have b : ContDiff ℝ ∞ (fun q : Four => q.2.2.1) := contDiff_snd.snd.fst
  have c : ContDiff ℝ ∞ (fun q : Four => q.2.2.2) := contDiff_snd.snd.snd
  exact (contDiff_fst.mul contDiff_fst).sub (((a.mul a).add (b.mul b)).add (c.mul c))
lemma smooth_G (u v : Four) : ContDiff ℝ ∞ (fun q => G q u v) :=
  ((dual u).contDiff.mul (dual v).contDiff).sub (smooth_mass.mul contDiff_const)

variable {q : Four} {t : Lie.Tensor}

lemma applied (ht : transverse q t) (u v a b : Four) :
    t (S u v q q a) b = G q v a • t u b - G q u a • t v b := by
  simp only [S,add_apply,smul_apply,L_apply,map_add,
    map_sub,_root_.map_smul,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    ht.2,smul_zero,zero_sub,sub_zero,smul_sub,G,mass,sub_smul,smul_smul]
  rw [m_comm a q,m_comm a u,m_comm a v]
  abel

lemma applied' (ht : transverse q t) (u v a b : Four) :
    t b (S u v q q a) = G q v a • t b u - G q u a • t b v := by
  rw [ht.1,applied ht,ht.1 u,ht.1 v]

def diff (q : Four) (t : Lie.Tensor) (u v a b c d : Four) :=
  G q u a * M t v b c d - G q v a * M t u b c d +
  (G q u b * M t a v c d - G q v b * M t a u c d) +
  (G q u c * M t a b v d - G q v c * M t a b u d) +
  (G q u d * M t a b c v - G q v d * M t a b c u)

theorem weak (h : Regular μ p T) (hb : ∀ i, Lie.Inf μ p T (K i))
    (ht : ∀ᵐ x ∂μ, transverse (p x) (T x)) (u v a b c d : Four) :
    Vanish μ p (fun x => diff (p x) (T x) u v a b c d) := by
  apply ((pivot h hb u v a b c d).mul (g := fun _ => -1) contDiff_const).congr
  filter_upwards [ht] with x hx
  simp only [act,density,M,applied hx,applied' hx,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,diff]
  ring

open Polarization (sign)
open Null (U)

def eps (i : Ix) := -sign i

lemma vanish_sum {w : Ix → Y → ℝ} (h : ∀ i, Vanish μ p (w i)) :
    Vanish μ p (fun x => ∑ i, eps i * w i x) := by
  have h' (i : Ix) := (h i).mul (g := fun _ => eps i) contDiff_const
  simpa only [Fin.sum_univ_four] using! (((h' 0).add (h' 1)).add (h' 2)).add (h' 3)

lemma vsub {w z : Y → ℝ} (h : Vanish μ p w) (k : Vanish μ p z) :
    Vanish μ p (fun x => w x - z x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using!
    h.add (k.mul (g := fun _ => -1) contDiff_const)

lemma split (a : Four) : ∑ i, (sign i * mink a (U i)) • U i = a := by
  simp only [Fin.sum_univ_four]
  ext <;> norm_num [mink,Pairing.dot,sign,U,e,v,dir,show (3 : Ix) ≠ 0 by decide,show (2 : Ix) ≠ 0 by decide]

lemma contracted (q : Four) : ∑ i, eps i * G q (U i) (U i) = 3 * mass q := by
  simp only [Fin.sum_univ_four]
  norm_num [G,mass,eps,mink,Pairing.dot,sign,U,e,v,dir,show (3 : Ix) ≠ 0 by decide,show (2 : Ix) ≠ 0 by decide]
  ring

lemma collapse (q a : Four) :
    ∑ i, (eps i * G q (U i) a) • U i = mass q • a - mink q a • q := by
  conv => rhs; lhs; rhs; rw [← split a]
  conv => rhs; rhs; rhs; rw [← split q]
  simp only [Finset.smul_sum,← Finset.sum_sub_distrib,smul_smul,← sub_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [G,m_comm a,eps]
  ring

end SpinGap.Pilot.Mass
