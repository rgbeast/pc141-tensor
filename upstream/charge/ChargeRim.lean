module

public import ChargeSpatial

@[expose] public section

open scoped ContDiff

/-! In the original representation, conservation moves the time
derivative of the charge onto the three spatial derivatives of the
compact cutoff. This identity holds on both open half-strips. -/
open MeasureTheory Set Filter Topology Function
open scoped Real InnerProductSpace
noncomputable section
namespace SpinGap.Pilot.ChargeBoundary
open Profile Tube Residual Wightman
open Flux (Ix)
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {d : Last.Data E} {F : System d L}
    {i : Fin n} {before : Bool} {y : Points n} {z : ℂ} {r : ℝ}

omit [AddCommGroup L] [Module ℂ L] in
lemma put_update (a : Fin n → L) (i : Fin n) (before : Bool) (x u : L) :
    update (put i before x a) (slot i before) u = put i before u a := by
  apply funext
  rw [Fin.forall_iff_succAbove (slot i before)]
  refine ⟨by rw [update_self,put_here],?_⟩
  intro j
  rw [update_of_ne (Fin.succAbove_ne _ _),put_other,put_other]

def inserted (A : StressTensor F) (a : Fin n → L) (i : Fin n) (before : Bool) (c : Ix) :=
  F.scalar (put i before (A.T c 0) a)

lemma minkowski (A : StressTensor F) (a : Fin n → L) (i : Fin n) (before : Bool)
    (f : RawTest (n+1)) :
    Joint.partialD (slope i before) (inserted A a i before 0) f =
      ∑ k : Fin 3, Joint.partialD (jet i before k.succ) (inserted A a i before k.succ) f := by
  have he := symbol_word A (put i before (A.T 0 0) a) 0 i before f
  rw [Fin.sum_univ_succ] at he
  simp only [put_update,jet_time,Polarization.sign,↓reduceIte,Fin.succ_ne_zero,
    Complex.ofReal_one,Complex.ofReal_neg,one_smul,neg_smul,Finset.sum_neg_distrib,
    ← sub_eq_add_neg,sub_eq_zero] at he
  exact he

def rimSide (A : StressTensor F) (a : Fin n → L) (i : Fin n) (before : Bool)
    (y : Points n) (b : Space3 → ℝ) (z : ℂ) :=
  -∑ k : Fin 3, ∫ x, gradient b k x • densityAt (inserted A a i before k.succ) i before y z x

theorem GoodWidth.move (h : GoodWidth i y r) (hz : depth before z ∈ Ioo (0:ℝ) r)
    (A : StressTensor F) (a : Fin n → L) {b : Space3 → ℝ}
    (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b) :
    side (Joint.partialD (slope i before) (inserted A a i before 0)) i before y b z =
      rimSide A a i before y b z := by
  let W (k : Fin 3) :=
    Joint.partialD (jet i before k.succ) (inserted A a i before k.succ)
  have hi (k : Fin 3) : Integrable (fun x => b x • densityAt (W k) i before y z x) :=
    (hb.continuous.smul (h.density_cont hz (W k))).integrable_of_hasCompactSupport hk.smul_right
  rw [side_apply]
  change (∫ x, b x • densityAt (Joint.partialD (slope i before)
    (inserted A a i before 0)) i before y z x) = _
  have he (x) : densityAt (Joint.partialD (slope i before) (inserted A a i before 0))
      i before y z x = ∑ k : Fin 3, densityAt (W k) i before y z x :=
    minkowski A a i before _
  simp_rw [he,Finset.smul_sum]
  rw [integral_finsetSum _ (fun k _ => hi k),rimSide,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun k _ => h.parts hz _ k hb hk)

def rimValue (A : StressTensor F) (a : Fin n → L) (i : Fin n)
    (y : Points n) (k : Fin 3) (z : ℂ) (x : Space3) :=
  let o := decide (z.im < 0)
  densityAt (inserted A a i o k.succ) i o y z x

def rim (A : StressTensor F) (a : Fin n → L) (i : Fin n)
    (y : Points n) (b : Space3 → ℝ) (z : ℂ) :=
  -∑ k : Fin 3, ∫ x, gradient b k x • rimValue A a i y k z x

theorem GoodWidth.rim_formula (h : GoodWidth i y r) (hz : z.im ≠ 0) (hr : |z.im| < r)
    (A : StressTensor F) (a : Fin n → L) {b : Space3 → ℝ}
    (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b) :
    velocityCharge (F.scalar (prior a i (A.T 0 0))) (F.scalar (later a i (A.T 0 0))) i y b z =
      rim A a i y b z := by
  rcases lt_or_gt_of_ne hz with hn|hp
  · have hd : depth true z ∈ Ioo (0:ℝ) r :=
      ⟨neg_pos.mpr hn,by rw [abs_of_neg hn] at hr; exact hr⟩
    have ht := h.move hd A a hb hk
    rw [side_apply] at ht
    simp only [velocityCharge,charge,ite_eq_left hn,rim,rimValue,decide_eq_true hn]
    exact ht
  · have hd : depth false z ∈ Ioo (0:ℝ) r :=
      ⟨hp,by rw [abs_of_pos hp] at hr; exact hr⟩
    have ht := h.move hd A a hb hk
    rw [side_apply] at ht
    simp only [velocityCharge,charge,ite_eq_right (not_lt_of_ge (le_of_lt hp)),rim,rimValue,decide_eq_false (not_lt_of_ge (le_of_lt hp))]
    exact ht

end SpinGap.Pilot.ChargeBoundary
