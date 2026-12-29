module

public import FockContract

@[expose] public section

/-! Linear creation and annihilation on symmetric states. The coefficient
in each operation is complex linear. Conjugation enters on taking adjoints. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Fock
open Profile Last Last.Bochner
open Shell
variable {n : ℕ} {u v : State} {A B : Kernel} {m : ℝ}

variable {a b : Space3 → ℂ} {K L : FreeScalar.Pair → ℂ}

def create (a : Space3 → ℂ) (u : State) := emit (fun k l => a k * u l)
def destroy (m : ℝ) (a : Space3 → ℂ) (u : State) := absorb m (fun k l => a k * u (k::l))

lemma create_fast (ha : Rapid a) (hu : Quick u) : Fast (fun k l => a k * u l) :=
  fun n => ha.tensor (hu n)

lemma destroy_fast (ha : Growth a) (hu : Quick u) : Fast (fun k l => a k * u (k::l)) := by
  intro n
  have hh := (hu.head n).times (ha.comp continuous_fst norm_fst_le)
  simpa only [mul_comm _ (a _)] using! hh

lemma create_short (a : Space3 → ℂ) {N : ℕ} (hu : ∀ l : Momenta, N < l.length → u l = 0)
    (l : Momenta) (h : N+1 < l.length) : create a u l = 0 := by
  apply emit_zero
  intro k r hr
  rw [hu r (by omega),mul_zero]

lemma destroy_short (m : ℝ) (a : Space3 → ℂ) {N : ℕ}
    (hu : ∀ l : Momenta, N < l.length → u l = 0)
    (l : Momenta) (h : N < l.length + 1) : destroy m a u l = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards with k
  simp only [hu (k::l) h,mul_zero,Pi.zero_apply]

lemma create_symm (a : Space3 → ℂ) (h : Symmetric u) : Symmetric (create a u) :=
  emit_symmetric (fun _ _ _ e => congrArg (_ * ·) (h e))

lemma destroy_symm (m : ℝ) (a : Space3 → ℂ) (h : Symmetric u) : Symmetric (destroy m a u) :=
  absorb_symm _ fun k _ _ e => congrArg (_ * ·) (h (e.cons k))

theorem Good.create (hu : Good u) (ha : Rapid a) : Good (Fock.create a u) := by
  obtain ⟨N,hN⟩ := hu.short
  exact ⟨(create_fast ha hu.quick).emit,create_symm _ hu.symm,N+1,create_short _ hN⟩

theorem Good.destroy (hu : Good u) (m : ℝ) (ha : Growth a) : Good (Fock.destroy m a u) := by
  obtain ⟨N,hN⟩ := hu.short
  exact ⟨(destroy_fast ha hu.quick).absorb m,destroy_symm _ _ hu.symm,N,
    fun l h => destroy_short _ _ hN l (by omega)⟩

lemma part_scale (m : ℝ) (u v : State) (c : ℂ) (n : ℕ) :
    part m u (fun l => c * v l) n = c * part m u v n := by
  rw [part,part,overlap_scale,mul_div_assoc]

lemma part_scale_left (m : ℝ) (u v : State) (c : ℂ) (n : ℕ) :
    part m (fun l => c * u l) v n = conj c * part m u v n := by
  rw [← part_hermitian,part_scale,map_mul,part_hermitian]

lemma part_absorb_left (m : ℝ) (n : ℕ) (h : Fast A) (hv : Quick v) :
    part m (absorb m A) v n = ∫ k, part m (A k) v n ∂σ m := by
  simp only [part,overlap_absorb_left m n h hv,integral_div]

lemma part_create (m : ℝ) (n : ℕ) (ha : Rapid a) (hu : Good u) (hv : Good v) :
    part m u (create a v) (n+1) = part m (destroy m (fun k => conj (a k)) u) v n := by
  rw [create,destroy,part_emit m n hu (create_fast ha hv.quick),
    part_absorb_left m n (destroy_fast ha.conjugate.growth hu.quick) hv.quick]
  apply integral_congr_ae
  filter_upwards with k
  rw [part_scale,part_scale_left,starRingEnd_self_apply]

theorem adjoint_create (m : ℝ) (ha : Rapid a) (hu : Good u) (hv : Good v) :
    bracket m u (create a v) = bracket m (destroy m (fun k => conj (a k)) u) v := by
  rw [shift_sum m hu _ (show create a v [] = 0 from rfl)]
  exact tsum_congr (fun n => part_create m n ha hu hv)

theorem adjoint_destroy (m : ℝ) (ha : Rapid a) (hu : Good u) (hv : Good v) :
    bracket m u (destroy m a v) = bracket m (create (fun k => conj (a k)) u) v := by
  rw [← bracket_hermitian,← bracket_hermitian m v (create _ _),adjoint_create m ha.conjugate hv hu]
  simp only [starRingEnd_self_apply]

end SpinGap.Pilot.Fock
