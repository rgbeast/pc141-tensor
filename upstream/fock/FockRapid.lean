module

public import ShellMain

@[expose] public section

/-! Momentum integrations preserve continuity and rapid decrease in all
remaining variables. Only a temperate measure is required. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Fock
open Profile Last Last.Bochner
open Shell
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedAddCommGroup Z] {f g : X → ℂ}

lemma rapid_zero : Rapid (fun _ : X => (0:ℂ)) :=
  ⟨continuous_const,fun _ => ⟨0,le_rfl,by simp⟩⟩

lemma rapid_add (hf : Rapid f) (hg : Rapid g) : Rapid (fun x => f x + g x) := by
  simpa only [mul_neg_one,sub_neg_eq_add] using! hf.sub (hg.times (Growth.const (-1)))

lemma rapid_sum {I : Type} {u : I → X → ℂ} (s : Finset I) (h : ∀ i, Rapid (u i)) :
    Rapid (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using! (rapid_zero (X := X))
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact rapid_add (h a) ih

lemma compose {p : Y → X} (hf : Rapid f) (hp : Continuous p) (h : ∀ y, ‖y‖ ≤ ‖p y‖) :
    Rapid (fun y => f (p y)) :=
  hf.pull hp zero_le_one (fun y => by rw [one_mul]; exact add_le_add_right (h y) _)

lemma slice {F : X × Y → ℂ} (h : Rapid F) (y : Y) : Rapid (fun x => F (x,y)) :=
  compose h (continuous_id.prodMk continuous_const) (fun x => norm_fst_le (x,y))

lemma slice' {F : X × Y → ℂ} (h : Rapid F) (x : X) : Rapid (fun y => F (x,y)) :=
  compose h (continuous_const.prodMk continuous_id) (fun y => norm_snd_le (x,y))

lemma rapid_swap {F : X × Y → ℂ} (h : Rapid F) : Rapid (fun z : Y × X => F (z.2,z.1)) :=
  compose h continuous_swap (fun z => by simp [Prod.norm_def,max_comm])

variable {F : X × Y → ℂ} (h : Rapid F)
include h

theorem split_bound (k n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ x y, size y ^ n * ‖F (x,y)‖ ≤ C * (size x ^ k)⁻¹ := by
  obtain ⟨C,hC,hb⟩ := h.bound (k+n)
  refine ⟨C,hC,fun x y => ?_⟩
  rw [← div_eq_mul_inv,le_div_iff₀ (pow_pos (size_pos x) _),mul_comm,← mul_assoc]
  apply le_trans _ (hb (x,y))
  rw [pow_add]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact mul_le_mul (pow_le_pow_left₀ (size_pos _).le (size_fst (x,y)) k)
    (pow_le_pow_left₀ (size_pos _).le (size_snd (x,y)) n)
    (pow_pos (size_pos _) _).le (pow_pos (size_pos _) _).le

variable [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.HasTemperateGrowth]

omit [BorelSpace X] in
theorem majorant (n : ℕ) : ∃ B : X → ℝ, Integrable B μ ∧
    ∀ x y, size y ^ n * ‖F (x,y)‖ ≤ B x := by
  obtain ⟨C,_,hc⟩ := split_bound h μ.integrablePower n
  exact ⟨_,(inv_int μ).const_mul C,hc⟩

theorem integrate : Rapid (fun y => ∫ x, F (x,y) ∂μ) := by
  constructor
  · obtain ⟨B,hB,hb⟩ := majorant h μ 0
    simp only [pow_zero,one_mul] at hb
    exact continuous_of_dominated (fun y => (slice h y).cont.aestronglyMeasurable)
      (fun y => ae_of_all _ fun x => hb x y) hB (ae_of_all _ fun x => (slice' h x).cont)
  intro n
  obtain ⟨B,hB,hb⟩ := majorant h μ n
  have hn (x : X) : 0 ≤ B x :=
    (mul_nonneg (pow_pos (size_pos _) _).le (norm_nonneg _)).trans (hb x 0)
  refine ⟨_,integral_nonneg (μ := μ) hn,fun y => ?_⟩
  apply (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
    (pow_pos (size_pos _) _).le).trans
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ =>
    mul_nonneg (pow_pos (size_pos _) _).le (norm_nonneg _)) hB (ae_of_all _ fun x => hb x y)

end SpinGap.Pilot.Fock
