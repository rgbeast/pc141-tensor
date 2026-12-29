module

public import FockTuple

@[expose] public section

/-! Symmetric creation is an unnormalized sum over choices of one
outgoing line. The factorial is carried by the scalar product. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Fock
open Profile Last Last.Bochner
open Shell
variable {n : ℕ} {u v : State} {A B : Kernel} {m : ℝ}

def Symmetric (u : State) := ∀ ⦃l r⦄, List.Perm l r → u l = u r

def emit : Kernel → State
  | _, [] => 0
  | A, k::l => A k l + emit (fun j r => A j (k::r)) l

@[simp] lemma emit_nil (A : Kernel) : emit A [] = 0 := rfl
lemma emit_cons (A : Kernel) (k : Space3) (l : Momenta) :
    emit A (k::l) = A k l + emit (fun j r => A j (k::r)) l := rfl

lemma emit_symmetric (h : ∀ k, Symmetric (A k)) : Symmetric (emit A) := by
  intro l r e
  induction e generalizing A with
  | nil => rfl
  | cons k e ih =>
    rw [emit_cons,emit_cons,h k e]
    exact congrArg (_ + ·) (ih (A := fun j r => A j (k::r))
      fun j _ _ he => h j (he.cons k))
  | swap k j l =>
    have he : (fun p r => A p (j::k::r)) = fun p r => A p (k::j::r) :=
      funext fun p => funext fun r => h _ (.swap _ _ _)
    simp only [emit_cons,he]
    ring
  | trans _ _ i j => exact (i h).trans (j h)

lemma emit_ext (l : Momenta) (h : ∀ k (r : Momenta), r.length + 1 = l.length → A k r = B k r) :
    emit A l = emit B l := by
  induction l generalizing A B with
  | nil => rfl
  | cons k l ih =>
    rw [emit_cons,emit_cons,h k l rfl]
    exact congrArg (_ + ·) (ih fun j r hr => h j (k::r) (congrArg Nat.succ hr))

lemma emit_zero (l : Momenta) (h : ∀ k (r : Momenta), r.length + 1 = l.length → A k r = 0) :
    emit A l = 0 := by
  induction l generalizing A with
  | nil => rfl
  | cons k l ih =>
    rw [emit_cons,h k l rfl,zero_add]
    exact ih fun j r hr => h j (k::r) (congrArg Nat.succ hr)

lemma emit_add (A B : Kernel) (l : Momenta) :
    emit (fun k r => A k r + B k r) l = emit A l + emit B l := by
  induction l generalizing A B with
  | nil => simp
  | cons k l ih =>
    rw [emit_cons,emit_cons,emit_cons,ih]
    ring

lemma emit_scale (c : ℂ) (A : Kernel) (l : Momenta) :
    emit (fun k r => c * A k r) l = c * emit A l := by
  induction l generalizing A with
  | nil => simp
  | cons k l ih =>
    rw [emit_cons,emit_cons,ih,mul_add]

lemma emit_tuple (A : Kernel) (x : Tuple (n+1)) :
    emit A (List.ofFn x) = ∑ i, A (x i) (List.ofFn (extract i x).2) := by
  induction n generalizing A with
  | zero => simp [List.ofFn_succ,emit_cons]
  | succ n ih =>
    rw [List.ofFn_succ,emit_cons,Fin.sum_univ_succ,ih]
    apply congrArg (_ + ·)
    apply Finset.sum_congr rfl
    intro i _
    rw [remove_cons]

end SpinGap.Pilot.Fock
