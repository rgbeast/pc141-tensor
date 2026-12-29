module

public import FockBracket

@[expose] public section

/-! Contraction in an incoming line. Fubini and the sector estimates
give both continuity of the result and the scalar product identity. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Fock
open Profile Last Last.Bochner
open Shell
variable {n : ℕ} {u v : State} {A B : Kernel} {m : ℝ}

def absorb (m : ℝ) (A : Kernel) (l : Momenta) := ∫ k, A k l ∂σ m

lemma Fast.absorb (h : Fast A) (m : ℝ) : Quick (Fock.absorb m A) :=
  fun n => integrate (h n) _

lemma absorb_symm (m : ℝ) (h : ∀ k, Symmetric (A k)) : Symmetric (absorb m A) := by
  intro l r e
  exact integral_congr_ae (ae_of_all _ fun k => h k e)

lemma absorb_add (m : ℝ) (ha : Fast A) (hb : Fast B) (l : Momenta) :
    absorb m (fun k r => A k r + B k r) l = absorb m A l + absorb m B l :=
  integral_add ((ha.fixed l).integrable _) ((hb.fixed l).integrable _)

lemma absorb_scale (m : ℝ) (c : ℂ) (A : Kernel) (l : Momenta) :
    absorb m (fun k r => c * A k r) l = c * absorb m A l := integral_const_mul _ _

lemma overlap_absorb (m : ℝ) (n : ℕ) (hu : Quick u) (h : Fast A) :
    overlap m n u (absorb m A) = ∫ k, overlap m n u (A k) ∂σ m := by
  have hp : Rapid (fun x : Space3 × Tuple n => A x.1 (List.ofFn x.2) *
      conj (u (List.ofFn x.2))) :=
    (h n).times ((hu n).conjugate.growth.comp continuous_snd norm_snd_le)
  have he : Integrable (fun z : Space3 × Tuple n =>
      conj (u (List.ofFn z.2)) * A z.1 (List.ofFn z.2)) ((σ m).prod (sector m n)) := by
    simpa only [mul_comm (conj _)] using! hp.integrable ((σ m).prod (sector m n))
  simp only [overlap,average,absorb,← integral_const_mul]
  exact (integral_integral_swap (f := fun k x => conj (u (List.ofFn x)) * A k (List.ofFn x)) he).symm

lemma overlap_absorb_left (m : ℝ) (n : ℕ) (h : Fast A) (hv : Quick v) :
    overlap m n (absorb m A) v = ∫ k, overlap m n (A k) v ∂σ m := by
  rw [← overlap_hermitian,overlap_absorb m n hv h,← integral_conj]
  simp only [overlap_hermitian]

lemma part_emit (m : ℝ) (n : ℕ) (hu : Good u) (h : Fast A) :
    part m u (emit A) (n+1) =
      ∫ k, part m (fun l => u (k::l)) (A k) n ∂σ m := by
  simp only [part,overlap_emit m n hu h,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    integral_div]
  exact mul_div_mul_left _ _ (by exact_mod_cast Nat.succ_ne_zero n : (n:ℂ)+1 ≠ 0)

end SpinGap.Pilot.Fock
