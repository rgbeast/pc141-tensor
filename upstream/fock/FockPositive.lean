module

public import FockSmear

@[expose] public section

/-! Finite polynomial positivity on symmetric wave functions. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Fock
open Profile Last Last.Bochner
open Shell
variable {n : ℕ} {u v : State} {A B : Kernel} {m : ℝ}

open Reconstruction
variable {I : Type} {z : I → State}

lemma bracket_zero (m : ℝ) (u : State) : bracket m u (fun _ => 0) = 0 := by
  simpa only [zero_mul] using! bracket_scale m u u 0

lemma bracket_sum (m : ℝ) (s : Finset I) (hu : Good u) (hz : ∀ i, Good (z i)) :
    bracket m u (fun l => ∑ i ∈ s, z i l) = ∑ i ∈ s, bracket m u (z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bracket_zero]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [bracket_add m hu (hz a) (Good.sum s hz),ih]

lemma bracket_sum_left (m : ℝ) (s : Finset I) (hz : ∀ i, Good (z i)) (hu : Good u) :
    bracket m (fun l => ∑ i ∈ s, z i l) u = ∑ i ∈ s, bracket m (z i) u := by
  rw [← bracket_hermitian,bracket_sum m s hu hz,map_sum]
  simp only [bracket_hermitian]

def polynomial (z : I → State) (c : I →₀ ℂ) (l : Momenta) :=
  ∑ i ∈ c.support, c i * z i l

lemma polynomial_good (hz : ∀ i, Good (z i)) (c : I →₀ ℂ) : Good (polynomial z c) :=
  Good.sum _ (fun i => (hz i).scale _)

lemma form_eq_bracket (m : ℝ) (hz : ∀ i, Good (z i)) (c d : I →₀ ℂ) :
    form (fun i j => bracket m (z i) (z j)) c d =
    bracket m (polynomial z c) (polynomial z d) := by
  have h₁ (i : I) := (hz i).scale (c i)
  have h₂ (i : I) := (hz i).scale (d i)
  rw [show polynomial z c = (fun l => ∑ i ∈ c.support, c i * z i l) from rfl,
    bracket_sum_left m _ h₁ (polynomial_good hz _)]
  simp only [form,Finsupp.sum,bracket_scale_left]
  apply Finset.sum_congr rfl
  intro i _
  rw [show polynomial z d = (fun l => ∑ j ∈ d.support, d j * z j l) from rfl,
    bracket_sum m _ (hz i) h₂]
  simp only [bracket_scale]

theorem positive (m : ℝ) (hz : ∀ i, Good (z i)) :
    KernelPositive (fun i j => bracket m (z i) (z j)) := by
  intro c
  rw [form_eq_bracket m hz]
  refine ⟨bracket_nonnegative m (polynomial_good hz _),?_⟩
  have he := congrArg Complex.im (bracket_hermitian m (polynomial z c) (polynomial z c))
  rw [Complex.conj_im] at he
  linarith

end SpinGap.Pilot.Fock
