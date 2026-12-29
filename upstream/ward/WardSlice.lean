module

public import WardCylinder
public import WardJump

@[expose] public section

open scoped ContDiff

/-! The flux integrand at every nonzero Euclidean time. At equal
time no value is required when identifying the two integrals. -/
open MeasureTheory Set Filter Topology Function
open scoped Real InnerProductSpace
noncomputable section
namespace SpinGap.Pilot.ChargeBoundary
open Profile Tube
variable {n : ℕ}
open Wightman
open Fields (Args)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {d : Last.Data E} {F : System d L}
    {Tag : Type} {r : Tag → ℕ} {M : Multiplet F r} {A : StressTensor F}
open Multi
open Flux (Ix)
variable {i : Fin n} {a : Four} {q y : Points n} {t : ℝ} {θ : ℝ → ℝ} {b : Space3 → ℝ}

lemma charge_axis (A : StressTensor F) (u : Fin n → L) (i : Fin n) (y : Points n)
    (b : Space3 → ℝ) (t : ℝ) :
    fieldCharge A u i y b (axisTime t) =
      ∫ x, b x • densityAt (inserted A u i (orderAt t) 0) i (orderAt t) y (axisTime t) x := by
  rcases lt_or_ge t 0 with ht|ht
  · rw [fieldCharge,charge,ite_eq_left (by rwa [axis_im]),show orderAt t = true by simp [orderAt,ht]]
    rfl
  rw [fieldCharge,charge,ite_eq_right (by rw [axis_im]; exact not_lt.mpr ht),
    show orderAt t = false by simp [orderAt,not_lt.mpr ht]]
  rfl

lemma Fits.off (h : Fits i a q θ) (u : Fin n → Args r) (ht : t ∈ tsupport θ)
    (hn : t ≠ 0) (x : Space3) : q i + (t,x) ∈ Off (pack u q) := by
  intro z hz he
  obtain ⟨j,rfl⟩ := mem_pack.mp hz
  have hv : (q j).1 - (q i).1 = t := by
    rw [show (q j).1 = (q i).1 + t from congrArg Prod.fst he,add_sub_cancel_left]
  have hj := h.unique j (hv.symm ▸ ht)
  rw [hj,sub_self] at hv
  exact hn hv.symm

lemma time_slice (J : M.Contains A) (hw : F.Fixed) (u : Fin n → Args r)
    (h : Fits i a q θ) (ht : t ∈ tsupport θ) (hn : t ≠ 0)
    (hθ : ContDiff ℝ ∞ θ) (hb : ContDiff ℝ ∞ b) :
    (∫ x : Space3, term J (pack u q) (cylinder (q i) θ b) 0 (q i + (t,x))) =
      -((↑(deriv θ t) : ℂ) * fieldCharge A (M.label ∘ u) i (gaps a q) b (axisTime t)) := by
  rw [charge_axis,← integral_const_mul,← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  rw [term,cylinder_time _ hθ hb,component_axis J hw u i hn (h.room t ht),wick_zero,
    Complex.real_smul,Complex.ofReal_mul]
  ring

lemma space_slice (J : M.Contains A) (hw : F.Fixed) (u : Fin n → Args r)
    (hq : ordered q) (h : Fits i a q θ) (ht : t ∈ tsupport θ) (hn : t ≠ 0)
    (hθ : ContDiff ℝ ∞ θ) (hb : ContDiff ℝ ∞ b) (k : Fin 3) :
    (∫ x : Space3, term J (pack u q) (cylinder (q i) θ b) k.succ (q i + (t,x))) =
      (θ t : ℂ) * ((∫ x, gradient b k x • rimValue A (M.label ∘ u)
        i (gaps a q) k (axisTime t) x) * Complex.I) := by
  rw [← integral_mul_const,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have hp := (simple_pack (u := u)).mpr (injective_of_order hq)
  rw [term,cylinder_space _ hθ hb,J.symmetric hw hp (h.off u ht hn x),
    component_axis J hw u i hn (h.room t ht),wick_space,Complex.ofReal_mul,
    Complex.real_smul,rimValue]
  simp only [axis_im,orderAt]
  ring

lemma outside_slice (J : M.Contains A) (P : Config r) (p : Four) (b : Space3 → ℝ)
    (ht : t ∉ tsupport θ) (c : Ix) :
    (∫ x : Space3, term J P (cylinder p θ b) c (p + (t,x))) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards with x
  have hz := cylinder_zero (p := p) (z := p + (t,x)) (θ := θ) (by simpa using! ht) b
  rw [term,(Flux.d_constant c hz).eq_of_nhds,Complex.ofReal_zero,zero_mul]
  rfl

theorem vertical_slice (J : M.Contains A) (hw : F.Fixed) (u : Fin n → Args r)
    (hq : ordered q) (h : Fits i a q θ) (hn : t ≠ 0)
    (hθ : ContDiff ℝ ∞ θ) (hb : ContDiff ℝ ∞ b) (v : ℂ) :
    verticalFlux (fieldCharge A (M.label ∘ u) i (gaps a q) b)
      (extend (rim A (M.label ∘ u) i (gaps a q) b) v) θ t =
      -∑ c : Ix, ∫ x : Space3, term J (pack u q) (cylinder (q i) θ b) c (q i + (t,x)) := by
  by_cases ht : t ∈ tsupport θ
  · rw [Fin.sum_univ_succ,time_slice J hw u h ht hn hθ hb]
    simp only [space_slice J hw u hq h ht hn hθ hb,← Finset.mul_sum,← Finset.sum_mul,
      verticalFlux,extend,axis_im,ite_eq_right hn,rim]
    ring
  simp only [(outside _ _ ht).eq_of_nhds,outside_slice J _ _ b ht,Finset.sum_const_zero,neg_zero]

end SpinGap.Pilot.ChargeBoundary
