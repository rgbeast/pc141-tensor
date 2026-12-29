module

public import CriterionScore

@[expose] public section

/-! The literal list of vacuum questions, fixed by the probes, labels
and involution. Repeated entries are counted with multiplicity. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Criterion
open Profile Last Last.Bochner
open Corr (SpaceTest)
open Reeh
variable {f g : SpaceTest} {S : Set H4} {p : H4}
open Cluster
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {u v : E} {μ : Measure H4}
open Reconstruction Wightman Wightman.FieldsOn
open Flux (Ix)
variable {L : Type} [AddCommGroup L] [Module ℂ L] {W : Functionals L}
    {R : Labels L} {V : Cyclic W.kernel E} {T : Ix → Ix → L}
    {B C : L} {i j : Ix} {D : ℝ}
open ChargeBoundary
variable {a : ℝ} {q : Window} {J : Finset L} {Tag : Type} {rank : Tag → ℕ}

abbrev Index (J : Finset L) :=
  (Ix × Ix × Fin 2 × Fin 2) ⊕ (Ix × Ix × Ix) ⊕ (↥J × Fin 3 × Fin 3) ⊕ (Fin 2 × Fin 2)

omit [AddCommGroup L] [Module ℂ L] in
theorem count (J : Finset L) : Fintype.card (Index J) = 132 + 9 * J.card := by
  simp only [Index,Ix,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin]
  ring

variable (P : Probes D) (A : L →ₛₗ[starRingEnd ℂ] L) (T : Ix → Ix → L)
    (J : Finset L)

def block {I : Type} (p : I → Words L) (k l : I) :=
  dagger A (p k) ++ p l

def questions : Index J → Words L
  | .inl (i,j,k,l) =>
    block A (equation ![T i j,T j i] (fun _ => ContinuousLinearMap.id ℂ SpaceTest) P.f) k l
  | .inr (.inl (j,k,l)) =>
    block A (equation (fun i => T i j) partialLast P.f) k l
  | .inr (.inr (.inl (B,k,l))) =>
    block A (terms (T 0 0) B.1 P.q.test P.f) k l
  | .inr (.inr (.inr (k,l))) =>
    [(![T 1 2,T 0 2] k,Corr.adj (pulse (![0,1] k))),
      (![T 1 2,T 0 2] l,convolution P.g (pulse (![0,1] l)))]

lemma block_length {I : Type} (p : I → Words L) (k l : I) :
    (block A p k l).length = (p k).length + (p l).length := by
  simp [block,dagger]

omit [AddCommGroup L] [Module ℂ L] in
lemma term_size (B C : L) (f g : SpaceTest) (k : Fin 3) :
    (terms B C f g k).length ∈ Icc 1 2 := by
  fin_cases k <;> simp [terms]

theorem size (z : Index J) : (questions P A T J z).length ∈ Icc 2 4 := by
  rcases z with ⟨i,j,k,l⟩|⟨j,k,l⟩|⟨B,k,l⟩|⟨_k,_l⟩
  · simp [questions,block_length,equation]
  · simp [questions,block_length,equation]
  · rw [questions,block_length,Set.mem_Icc]
    have h₁ := Set.mem_Icc.mp (term_size (T 0 0) B.1 P.q.test P.f k)
    have h₂ := Set.mem_Icc.mp (term_size (T 0 0) B.1 P.q.test P.f l)
    omega
  · simp [questions]

end SpinGap.Pilot.Criterion
