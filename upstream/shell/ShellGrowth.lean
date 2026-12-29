module

public import ShellRapid

@[expose] public section

/-! Continuous functions of polynomial growth act by multiplication
on the rapidly decreasing functions. No smoothness assumption is needed. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Shell
open Profile Last Last.Bochner
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedAddCommGroup Z] {f g : X → ℂ}

structure Growth (f : X → ℂ) : Prop where
  cont : Continuous f
  bound : ∃ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * size x ^ n

namespace Growth
variable (hf : Growth f) (hg : Growth g)

lemma const (a : ℂ) : Growth (fun _ : X => a) :=
  ⟨continuous_const,0,‖a‖,norm_nonneg _,by simp⟩

include hf in
lemma comp {p : Y → X} (hp : Continuous p) (hb : ∀ y, ‖p y‖ ≤ ‖y‖) :
    Growth (fun y => f (p y)) := by
  obtain ⟨k,C,hC,h⟩ := hf.bound
  exact ⟨hf.cont.comp hp,k,C,hC,fun y => (h _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (size_pos _).le (add_le_add_right (hb _) 1) _) hC)⟩

include hf hg

lemma mul : Growth (fun x => f x * g x) := by
  obtain ⟨k,C,hC,h⟩ := hf.bound
  obtain ⟨l,D,hD,d⟩ := hg.bound
  refine ⟨hf.cont.mul hg.cont,k+l,C*D,mul_nonneg hC hD,fun x => ?_⟩
  rw [norm_mul,pow_add,mul_mul_mul_comm]
  exact mul_le_mul (h x) (d x) (norm_nonneg _) (mul_nonneg hC (pow_pos (size_pos x) _).le)

lemma add : Growth (fun x => f x + g x) := by
  obtain ⟨k,C,hC,h⟩ := hf.bound
  obtain ⟨l,D,hD,d⟩ := hg.bound
  refine ⟨hf.cont.add hg.cont,k+l,C+D,add_nonneg hC hD,fun x => ?_⟩
  rw [add_mul]
  apply (norm_add_le _ _).trans
  exact add_le_add ((h x).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (one_size x) (Nat.le_add_right _ _)) hC))
    ((d x).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (one_size x) (Nat.le_add_left _ _)) hD))

lemma sub : Growth (fun x => f x - g x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using! hf.add ((const (-1)).mul hg)

end Growth

namespace Rapid

lemma of_schwartz [NormedSpace ℝ X] (a : SchwartzMap X ℂ) : Rapid ⇑a := by
  refine ⟨a.continuous,fun n => ?_⟩
  have h (x : X) := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ)
    (m := (n,0)) (k := n) (n := 0) le_rfl le_rfl a x
  simp only [norm_iteratedFDeriv_zero] at h
  exact ⟨_,(mul_nonneg (pow_pos (size_pos 0) _).le (norm_nonneg _)).trans (h 0),h⟩

lemma pull (hf : Rapid f) {p : Y → X} (hp : Continuous p)
    {A : ℝ} (ha : 0 ≤ A) (hb : ∀ y, size y ≤ A * size (p y)) :
    Rapid (fun y => f (p y)) := by
  refine ⟨hf.cont.comp hp,fun n => ?_⟩
  obtain ⟨C,hC,h⟩ := hf.bound n
  refine ⟨A^n*C,by positivity,fun y => ?_⟩
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (size_pos y).le (hb y) n)
    (norm_nonneg _)).trans
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h _) (by positivity)

lemma times (hf : Rapid f) (hg : Growth g) : Rapid (fun x => f x * g x) := by
  obtain ⟨k,C,hC,h⟩ := hg.bound
  refine ⟨hf.cont.mul hg.cont,fun n => ?_⟩
  obtain ⟨D,hD,d⟩ := hf.bound (n+k)
  refine ⟨D*C,by positivity,fun x => ?_⟩
  rw [norm_mul,← mul_assoc]
  apply (mul_le_mul_of_nonneg_left (h x)
    (mul_nonneg (pow_pos (size_pos x) _).le (norm_nonneg _))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (d x) hC)
  rw [pow_add]
  exact le_of_eq (by ring)

lemma tensor {v : Y → ℂ} (hf : Rapid f) (hv : Rapid v) :
    Rapid (fun z : X × Y => f z.1 * v z.2) := by
  refine ⟨(hf.cont.comp continuous_fst).mul (hv.cont.comp continuous_snd),fun n => ?_⟩
  obtain ⟨C,hC,h⟩ := hf.bound n
  obtain ⟨D,hD,d⟩ := hv.bound n
  refine ⟨C*D,by positivity,fun x => ?_⟩
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (size_pos x).le (size_prod x.1 x.2) n)
    (norm_nonneg _)).trans
  rw [norm_mul,mul_pow,mul_mul_mul_comm]
  exact mul_le_mul (h x.1) (d x.2)
    (mul_nonneg (pow_pos (size_pos _) _).le (norm_nonneg _)) hC

lemma growth (hf : Rapid f) : Growth f := by
  obtain ⟨C,hC,h⟩ := hf.bounded
  exact ⟨hf.cont,0,C,hC,by simpa using! h⟩

end Rapid

end SpinGap.Pilot.Shell
