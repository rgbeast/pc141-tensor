module

public import FockLinear

@[expose] public section

/-! Pair creation and annihilation. The definitions use ordered line
choices and leave any scalar normalization to the field. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Fock
open Profile Last Last.Bochner
open Shell
variable {n : ℕ} {u v : State} {A B : Kernel} {m : ℝ}

variable {a b : Space3 → ℂ} {K L : FreeScalar.Pair → ℂ}

def starPair (K : FreeScalar.Pair → ℂ) (x : FreeScalar.Pair) := conj (K x)
def row (K : FreeScalar.Pair → ℂ) (k l : Space3) := K (k,l)

def createPair (K : FreeScalar.Pair → ℂ) (u : State) : State :=
  emit (fun k => create (row K k) u)
def destroyPair (m : ℝ) (K : FreeScalar.Pair → ℂ) (u : State) : State :=
  absorb m (fun k => destroy m (row K k) (fun l => u (k::l)))

lemma row_rapid (h : Rapid K) (k : Space3) : Rapid (row K k) := slice' h k

lemma pair_fast (h : Rapid K) (hu : Quick u) : Fast (fun k => create (row K k) u) := by
  rintro (_|n)
  · simp only [List.ofFn_zero,create,emit_nil]
    exact rapid_zero
  simp only [create,emit_tuple]
  apply rapid_sum
  intro i
  let F : Space3 × Tuple (n+1) → FreeScalar.Pair × Tuple n :=
    fun z => ((z.1,z.2 i),(extract i z.2).2)
  have hc : Continuous F :=
    (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)).prodMk
      ((extract_cont i).comp continuous_snd).snd
  have he (z : Space3 × Tuple (n+1)) : ‖z‖ ≤ ‖F z‖ := by
    rw [Prod.norm_def]
    apply max_le
    · exact (norm_fst_le (F z).1).trans (norm_fst_le (F z))
    apply (le_extract i z.2).trans
    rw [Prod.norm_def]
    exact max_le ((norm_snd_le (F z).1).trans (norm_fst_le (F z))) (norm_snd_le (F z))
  exact compose (h.tensor (hu n)) hc he

lemma two_in (hu : Quick u) (n : ℕ) :
    Rapid (fun z : Space3 × (Space3 × Tuple n) => u (z.2.1 :: z.1 :: List.ofFn z.2.2)) := by
  let F : Space3 × (Space3 × Tuple n) → Space3 × Tuple (n+1) :=
    fun z => (z.2.1,prepend (z.1,z.2.2))
  have hc : Continuous F := continuous_snd.fst.prodMk
    (prepend_cont.comp (continuous_fst.prodMk continuous_snd.snd))
  have he (z : Space3 × (Space3 × Tuple n)) : ‖z‖ ≤ ‖F z‖ := by
    have hl : ‖(z.1,z.2.2)‖ ≤ ‖F z‖ := (le_prepend _).trans (norm_snd_le (F z))
    rw [Prod.norm_def,Prod.norm_def z.2]
    exact max_le ((norm_fst_le (z.1,z.2.2)).trans hl)
      (max_le (norm_fst_le (F z)) ((norm_snd_le (z.1,z.2.2)).trans hl))
  simpa only [F,prepend_list] using! compose (hu.head (n+1)) hc he

lemma pair_in_fast (m : ℝ) (h : Growth K) (hu : Quick u) :
    Fast (fun k => destroy m (row K k) (fun l => u (k::l))) := by
  intro n
  let F : Space3 × (Space3 × Tuple n) → FreeScalar.Pair := fun x => (x.2.1,x.1)
  have hc : Continuous F := continuous_snd.fst.prodMk continuous_fst
  have he (z : Space3 × (Space3 × Tuple n)) : ‖F z‖ ≤ ‖z‖ := by
    rw [Prod.norm_def]
    exact max_le ((norm_fst_le z.2).trans (norm_snd_le z)) (norm_fst_le z)
  have hh := (two_in hu n).times (h.comp hc he)
  have hh' : Rapid (fun z : Space3 × (Space3 × Tuple n) =>
      K (z.2.1,z.1) * u (z.2.1 :: z.1 :: List.ofFn z.2.2)) := by
    simpa only [F,mul_comm (K _)] using! hh
  exact integrate hh' (σ m)

theorem Good.createPair (hu : Good u) (h : Rapid K) : Good (Fock.createPair K u) := by
  obtain ⟨N,hN⟩ := hu.short
  refine ⟨(pair_fast h hu.quick).emit,emit_symmetric (fun k => create_symm _ hu.symm),N+2,?_⟩
  intro l hl
  apply emit_zero
  intro k r hr
  exact create_short _ hN r (by omega)

theorem Good.destroyPair (hu : Good u) (m : ℝ) (h : Growth K) :
    Good (Fock.destroyPair m K u) := by
  obtain ⟨N,hN⟩ := hu.short
  refine ⟨(pair_in_fast m h hu.quick).absorb m,
    absorb_symm m (fun k => destroy_symm _ _ (hu.head k).symm),N,?_⟩
  intro l hl
  apply integral_eq_zero_of_ae
  filter_upwards with k
  exact destroy_short m (row K k) (u := fun r => u (k::r)) (N := N)
    (fun r hr => hN _ (by simp; omega)) l (by omega)

end SpinGap.Pilot.Fock
