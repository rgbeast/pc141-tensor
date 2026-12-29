module

public import FockOverlap

@[expose] public section

/-! The scalar product on the common domain. All series are finite
for finite particle number, even with just one finite argument. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Fock
open Profile Last Last.Bochner
open Shell
variable {n : ℕ} {u v : State} {A B : Kernel} {m : ℝ}

def part (m : ℝ) (u v : State) (n : ℕ) : ℂ := overlap m n u v / n.factorial
def bracket (m : ℝ) (u v : State) := ∑' n, part m u v n

lemma part_zero (m : ℝ) (u v : State) : part m u v 0 = conj (u []) * v [] := by
  simp [part,overlap_zero]

lemma part_hermitian (m : ℝ) (u v : State) (n : ℕ) :
    conj (part m u v n) = part m v u n := by
  simp [part,overlap_hermitian]

lemma bracket_hermitian (m : ℝ) (u v : State) :
    conj (bracket m u v) = bracket m v u := by
  simp only [bracket,Complex.conj_tsum,part_hermitian]

lemma part_null (m : ℝ) (v : State) (h : ∀ l : Momenta, l.length = n → u l = 0) :
    part m u v n = 0 := by
  unfold part overlap average
  simp only [h _ (List.length_ofFn),map_zero,zero_mul,integral_zero,zero_div]

lemma bracket_series (m : ℝ) (hu : Short u) (v : State) : Summable (part m u v) := by
  obtain ⟨N,hN⟩ := hu
  apply summable_of_ne_finset_zero (s := Finset.range (N+1))
  intro n hn
  apply part_null
  intro l hl
  apply hN
  rw [Finset.mem_range] at hn
  omega

lemma bracket_nonnegative (m : ℝ) (hu : Good u) : 0 ≤ (bracket m u u).re := by
  rw [bracket,Complex.re_tsum (bracket_series m hu.short _)]
  apply tsum_nonneg
  intro n
  rw [part,Complex.div_natCast_re]
  exact div_nonneg (overlap_nonnegative m n hu.quick) (Nat.cast_nonneg _)

lemma bracket_vacuum (m : ℝ) (v : State) : bracket m vacuum v = v [] := by
  rw [bracket,tsum_eq_single 0,part_zero]
  · simp [vacuum]
  intro n hn
  apply part_null
  intro l h
  cases l
  · exact (hn h.symm).elim
  · rfl

lemma bracket_scale (m : ℝ) (u v : State) (c : ℂ) :
    bracket m u (fun l => c * v l) = c * bracket m u v := by
  rw [bracket,bracket,← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [part,part,overlap_scale,mul_div_assoc]

lemma bracket_add {w : State} (m : ℝ) (hu : Good u) (hv : Good v) (hw : Good w) :
    bracket m u (fun l => v l + w l) = bracket m u v + bracket m u w := by
  rw [bracket,bracket,bracket,← Summable.tsum_add (bracket_series m hu.short _) (bracket_series m hu.short _)]
  apply tsum_congr
  intro n
  simp only [part,overlap_add m n hu.quick hv.quick hw.quick,add_div]

lemma shift_sum (m : ℝ) (hu : Good u) (v : State) (h : v [] = 0) :
    bracket m u v = ∑' n, part m u v (n+1) := by
  rw [bracket,Summable.tsum_eq_zero_add (bracket_series m hu.short _),part_zero,h,mul_zero,zero_add]

end SpinGap.Pilot.Fock
