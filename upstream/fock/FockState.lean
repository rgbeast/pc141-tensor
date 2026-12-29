module

public import FockEmit

@[expose] public section

/-! The common finite-particle domain and basic operations on it. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Fock
open Profile Last Last.Bochner
open Shell
variable {n : ℕ} {u v : State} {A B : Kernel} {m : ℝ}

def Quick (u : State) := ∀ n : ℕ, Rapid (fun x : Tuple n => u (List.ofFn x))
def Fast (A : Kernel) :=
  ∀ n : ℕ, Rapid (fun x : Space3 × Tuple n => A x.1 (List.ofFn x.2))
def Short (u : State) := ∃ N : ℕ, ∀ l : Momenta, N < l.length → u l = 0

structure Good (u : State) : Prop where
  quick : Quick u
  symm : Symmetric u
  short : Short u

def vacuum : State
  | [] => 1
  | _::_ => 0

lemma good_vacuum : Good vacuum := by
  constructor
  · rintro (_|n)
    · refine ⟨?_,fun k => ⟨1,zero_le_one,fun x => ?_⟩⟩
      · simp only [List.ofFn_zero,vacuum]
        exact continuous_const
      have hz : x = 0 := Subsingleton.elim _ _
      rw [hz,Shell.size,norm_zero]
      simp [vacuum]
    · simpa only [List.ofFn_succ,vacuum] using! (rapid_zero (X := Tuple (n+1)))
  · intro l r h
    have hl := h.length_eq
    cases l <;> cases r <;> simp_all [vacuum]
  · exact ⟨0,fun l hl => by cases l <;> simp_all [vacuum]⟩

lemma Good.zero : Good (fun _ => 0) :=
  ⟨fun _ => rapid_zero,fun _ _ _ => rfl,0,fun _ _ => rfl⟩

lemma Good.add (hu : Good u) (hv : Good v) : Good (fun l => u l + v l) := by
  obtain ⟨n,hn⟩ := hu.short
  obtain ⟨k,hk⟩ := hv.short
  exact ⟨fun i => rapid_add (hu.quick i) (hv.quick i),
    fun _ _ e => congrArg₂ (· + ·) (hu.symm e) (hv.symm e),max n k,
    fun l h => by dsimp only; rw [hn _ (max_lt_iff.mp h).1,hk _ (max_lt_iff.mp h).2,add_zero]⟩

lemma Good.scale (hu : Good u) (c : ℂ) : Good (fun l => c * u l) := by
  obtain ⟨n,hn⟩ := hu.short
  refine ⟨fun i => ?_,fun _ _ e => congrArg (c * ·) (hu.symm e),n,
    fun l h => by dsimp only; rw [hn l h,mul_zero]⟩
  simpa only [mul_comm c] using! (hu.quick i).times (Growth.const c)

lemma Good.sum {I : Type} {v : I → State} (s : Finset I) (h : ∀ i, Good (v i)) :
    Good (fun l => ∑ i ∈ s, v i l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using! Good.zero
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a).add ih

lemma Quick.head (h : Quick u) : Fast (fun k l => u (k::l)) := by
  intro n
  have hh := compose (h (n+1)) prepend_cont le_prepend
  simpa only [prepend_list] using! hh

lemma Fast.fixed (h : Fast A) (l : Momenta) : Rapid (fun k => A k l) := by
  simpa only [List.ofFn_get] using! slice (h l.length) l.get

lemma Fast.emit (h : Fast A) : Quick (Fock.emit A) := by
  rintro (_|n)
  · simp only [List.ofFn_zero,emit_nil]
    exact rapid_zero
  simp_rw [emit_tuple]
  apply rapid_sum
  intro i
  exact compose (h n) (extract_cont i) (le_extract i)

lemma Good.head (h : Good u) (k : Space3) : Good (fun l => u (k::l)) := by
  obtain ⟨n,hn⟩ := h.short
  refine ⟨fun i => slice' (h.quick.head i) k,fun _ _ e => h.symm (e.cons k),n,?_⟩
  exact fun l e => hn _ (e.trans (by simp))

end SpinGap.Pilot.Fock
