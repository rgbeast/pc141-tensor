module

public import FockRapid

@[expose] public section

/-! Removal of a momentum from a finite tuple. The list description
avoids transports between sectors indexed by propositionally equal lengths. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Fock
open Profile Last Last.Bochner
open Shell
abbrev Tuple (n : ℕ) := Fin n → Space3
abbrev Momenta := List Space3
abbrev State := Momenta → ℂ
abbrev Kernel := Space3 → State
variable {n : ℕ} {u v : State} {A B : Kernel}

def extract (i : Fin (n+1)) (x : Tuple (n+1)) : Space3 × Tuple n :=
  (x i,fun j => x (i.succAbove j))

def prepend (x : Space3 × Tuple n) : Tuple (n+1) := Fin.cons x.1 x.2

lemma extract_cont (i : Fin (n+1)) : Continuous (extract i) :=
  (continuous_apply _).prodMk (continuous_pi fun _ => continuous_apply _)

lemma prepend_cont : Continuous (prepend (n := n)) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => exact continuous_fst
  | succ j =>
    simp only [prepend,Fin.cons_succ]
    exact (continuous_apply j).comp continuous_snd

lemma extract_le (i : Fin (n+1)) (x : Tuple (n+1)) : ‖extract i x‖ ≤ ‖x‖ := by
  rw [Prod.norm_def]
  exact max_le (norm_le_pi_norm x i)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => norm_le_pi_norm x _)

lemma le_extract (i : Fin (n+1)) (x : Tuple (n+1)) : ‖x‖ ≤ ‖extract i x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro j
  by_cases h : i = j
  · subst j
    exact norm_fst_le (extract i x)
  obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq (Ne.symm h)
  exact (norm_le_pi_norm (extract i x).2 a).trans (norm_snd_le _)

lemma extract_prepend (x : Space3 × Tuple n) : extract 0 (prepend x) = x := by
  ext i <;> simp [extract,prepend]

lemma le_prepend (x : Space3 × Tuple n) : ‖x‖ ≤ ‖prepend x‖ := by
  simpa only [extract_prepend] using! extract_le 0 (prepend x)

lemma prepend_list (x : Space3 × Tuple n) :
    List.ofFn (prepend x) = x.1 :: List.ofFn x.2 := by
  simp [prepend,List.ofFn_succ]

lemma remove_cons (x : Tuple (n+2)) (i : Fin (n+1)) :
    List.ofFn (extract i.succ x).2 =
    x 0 :: List.ofFn (extract i (fun j => x j.succ)).2 := by
  rw [List.ofFn_succ]
  simp [extract]

lemma move_front (x : Tuple (n+1)) (i : Fin (n+1)) :
    (List.ofFn x).Perm (x i :: List.ofFn (extract i x).2) := by
  induction n with
  | zero =>
    fin_cases i
    simp [List.ofFn_succ]
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      rw [List.ofFn_succ]
      exact List.Perm.refl _
    | succ i =>
      rw [List.ofFn_succ,remove_cons]
      exact ((ih (fun j => x j.succ) i).cons _).trans (List.Perm.swap _ _ _)

end SpinGap.Pilot.Fock
