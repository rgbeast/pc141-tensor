module

public import FockMain

@[expose] public section

/-! Translation is multiplication by the character of the sum of
positive shell momenta. The proof applies to arbitrary finite sectors. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Dynamics
open Profile Last Last.Bochner
open Shell Fock Reconstruction
open Corr (SpaceTest)
open Flux (Ix)
variable {n : ℕ} {u v : Fock.State} {A B : Fock.Kernel} {m : ℝ}
    {f g : SpaceTest} {c : Label} {l r : Words Label}

def momentum (m : ℝ) (l : Fock.Momenta) : H4 := (l.map (point m)).sum
def phase (m : ℝ) (x : H4) (l : Fock.Momenta) := wave x (momentum m l)
def move (m : ℝ) (x : H4) (u : Fock.State) (l : Fock.Momenta) := phase m x l * u l

lemma momentum_cons (m : ℝ) (k : Space3) (l : Fock.Momenta) :
    momentum m (k::l) = point m k + momentum m l := by simp [momentum]

lemma wave_sum (x p q : H4) : wave x (p+q) = wave x p * wave x q := by
  simp only [wave,inner_add_left,Complex.ofReal_add,add_mul,Complex.exp_add]

@[simp] lemma wave_origin (x : H4) : wave x 0 = 1 := by simp [wave]

lemma negative_cancel (x p : H4) : wave x (-p) * wave x p = 1 := by
  rw [← wave_sum,neg_add_cancel,wave_origin]

lemma phase_cons (m : ℝ) (x : H4) (k : Space3) (l : Fock.Momenta) :
    phase m x (k::l) = wave x (point m k) * phase m x l := by
  rw [phase,momentum_cons,wave_sum]
  rfl

lemma phase_pair (m : ℝ) (x : H4) (k j : Space3) (l : Fock.Momenta) :
    phase m x (k::j::l) = wave x (two m (k,j)) * phase m x l := by
  rw [phase_cons,phase_cons,← mul_assoc,← wave_sum]
  rfl

lemma phase_swap (m : ℝ) (x : H4) (k j : Space3) (l : Fock.Momenta) :
    phase m x (k::j::l) = phase m x (j::k::l) := by simp only [phase_cons,mul_left_comm]

@[simp] lemma phase_nil (m : ℝ) (x : H4) : phase m x [] = 1 := wave_origin x

lemma phase_symm (m : ℝ) (x : H4) : Symmetric (fun l => conj (phase m x l)) := by
  intro l r h
  simp only [phase,momentum,(h.map (point m)).sum_eq]

lemma emit_move (m : ℝ) (x : H4) (h : ∀ k l, B k l = phase m x (k::l) * A k l) :
    emit B = move m x (emit A) := by
  rw [show B = (fun k l => phase m x (k::l) * A k l) from funext fun k => funext (h k)]
  simpa only [starRingEnd_self_apply,move] using! (emit_factor (phase_symm m x) A).symm

lemma vacuum_move (m : ℝ) (x : H4) : move m x vacuum = vacuum := by
  funext l
  cases l <;> simp [vacuum,move]

lemma phase_product (m : ℝ) (x : H4) (l : Fock.Momenta) :
    conj (phase m x l) * phase m x l = 1 := by
  rw [phase,wave_star,← wave_add,neg_add_cancel,wave_zero]

end SpinGap.Pilot.Dynamics
