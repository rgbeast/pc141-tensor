module

public import FockMeasure

@[expose] public section

/-! Sector scalar products before the factorial weight. Extracting
one emitted line leaves exactly n+1 equal integrals. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Fock
open Profile Last Last.Bochner
open Shell
variable {n : ℕ} {u v : State} {A B : Kernel} {m : ℝ}

def overlap (m : ℝ) (n : ℕ) (u v : State) :=
  average m n (fun l => conj (u l) * v l)

lemma overlap_zero (m : ℝ) (u v : State) :
    overlap m 0 u v = conj (u []) * v [] := average_zero _ _

lemma overlap_hermitian (m : ℝ) (n : ℕ) (u v : State) :
    conj (overlap m n u v) = overlap m n v u := by
  simp only [overlap,average,← integral_conj,map_mul,starRingEnd_self_apply,mul_comm]

lemma overlap_nonnegative (m : ℝ) (n : ℕ) (hu : Quick u) :
    0 ≤ (overlap m n u u).re := by
  change 0 ≤ RCLike.re (overlap m n u u)
  rw [overlap,average,← integral_re ((hu n).cross (hu n) (sector m n))]
  apply integral_nonneg
  intro x
  simp only [mul_comm (conj _),Complex.mul_conj,RCLike.re_to_complex,Complex.ofReal_re]
  exact Complex.normSq_nonneg _

lemma overlap_scale (m : ℝ) (n : ℕ) (c : ℂ) (u v : State) :
    overlap m n u (fun l => c * v l) = c * overlap m n u v := by
  simp only [overlap,average,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  exact mul_left_comm _ _ _

lemma overlap_add {w : State} (m : ℝ) (n : ℕ) (hu : Quick u) (hv : Quick v) (hw : Quick w) :
    overlap m n u (fun l => v l + w l) = overlap m n u v + overlap m n u w := by
  simp only [overlap,average,mul_add]
  exact integral_add ((hu n).cross (hv n) _) ((hu n).cross (hw n) _)

lemma emit_factor (hu : Symmetric u) (A : Kernel) :
    (fun l => conj (u l) * emit A l) = emit (fun k l => conj (u (k::l)) * A k l) := by
  funext l
  induction l generalizing u A with
  | nil => simp
  | cons k l ih =>
    rw [emit_cons,mul_add,emit_cons]
    have hs : Symmetric (fun r => u (k::r)) := fun _ _ e => hu (e.cons k)
    have he := ih (A := fun j s => A j (k::s)) hs
    rw [he]
    congr 1
    apply emit_ext
    intro j r _
    rw [hu (List.Perm.swap j k r)]

lemma overlap_emit (m : ℝ) (n : ℕ) (hu : Good u) (h : Fast A) :
    overlap m (n+1) u (emit A) = (n+1 : ℂ) *
      ∫ k, overlap m n (fun l => u (k::l)) (A k) ∂σ m := by
  have hf : Fast (fun k l => conj (u (k::l)) * A k l) :=
    fun i => (hu.quick.head i).conjugate.mul (h i)
  rw [overlap,emit_factor hu.symm,average_emit m n hf]
  exact congrArg ((n+1 : ℂ) * ·) (integral_prod _ ((hf n).integrable ((σ m).prod (sector m n))))

end SpinGap.Pilot.Fock
