module

public import ReehEquation

@[expose] public section

/-! The squared norm of the localized current commutator defect
uses two, three and four field insertions only. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Reeh
open Profile Last Last.Bochner
open Reconstruction
open Corr (SpaceTest)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {W : Functionals L}
    {M : Motion E} {V : Cyclic W.kernel E}
open Cluster
variable {U : Set H4} {u : E} {l r : Words L} {G : Set L} {N : ℕ}
open Wightman
variable {I : Type} [Fintype I] {p : I → Words L} {c : I → ℂ}
open Flux (Ix)
variable {R : Labels L} {f g : SpaceTest} {T : Ix → Ix → L} {B : L}
variable {H : L} {φ ψ : SpaceTest}

def terms (H B : L) (φ ψ : SpaceTest) : Fin 3 → Words L :=
  ![[(H,φ),(B,ψ)],[(B,ψ),(H,φ)],[(B,-partialLast 0 ψ)]]

def signs : Fin 3 → ℂ := ![Complex.I,-Complex.I,-1]

def ChargeCheck (W : Functionals L) (H B : L) (φ ψ : SpaceTest) :=
  squareTest W (terms H B φ ψ) signs = 0

def defect (V : Cyclic W.kernel E) (H B : L) (φ : SpaceTest) : SpaceTest →L[ℂ] E :=
  Complex.I • (vectorSlot V [(H,φ)] [] B - vectorSlot V [] [(H,φ)] B) -
    (vectorSlot V [] [] B).comp (-partialLast 0)

omit [CompleteSpace E] in
lemma defect_apply (V : Cyclic W.kernel E) (H B : L) (φ ψ : SpaceTest) :
    defect V H B φ ψ =
      Complex.I • (V.ket [(H,φ),(B,ψ)] - V.ket [(B,ψ),(H,φ)]) -
      V.ket [(B,-partialLast 0 ψ)] := rfl

omit [CompleteSpace E] in
lemma defect_vector (V : Cyclic W.kernel E) (H B : L) (φ ψ : SpaceTest) :
    defect V H B φ ψ = vector V (terms H B φ ψ) signs := by
  rw [defect_apply,vector,Fin.sum_univ_three]
  change _ = Complex.I • V.ket [(H,φ),(B,ψ)] + (-Complex.I) • V.ket [(B,ψ),(H,φ)] +
    (-1:ℂ) • V.ket [(B,-partialLast 0 ψ)]
  rw [smul_sub,neg_smul,neg_one_smul,sub_eq_add_neg,sub_eq_add_neg]

omit [CompleteSpace E] in
theorem check_iff (V : Cyclic W.kernel E) :
    ChargeCheck W H B φ ψ ↔ defect V H B φ ψ = 0 := by
  rw [ChargeCheck,square_iff V,defect_vector]

omit [AddCommGroup L] [Module ℂ L] in
lemma terms_compact (H B : L) (hφ : HasCompactSupport ⇑φ) (hψ : HasCompactSupport ⇑ψ)
    (i : Fin 3) : Compact (terms H B φ ψ i) := by
  have he : HasCompactSupport (-⇑(partialLast 0 ψ)) := (compact_partial 0 hψ).neg
  fin_cases i
  · change Compact [(H,φ),(B,ψ)]
    simp [Compact,hφ,hψ]
  · change Compact [(B,ψ),(H,φ)]
    simp [Compact,hφ,hψ]
  · change Compact [(B,-partialLast 0 ψ)]
    simp [Compact,he]

lemma charge_matrix (l r : Words L) :
    matrix W (terms H B φ ψ) signs l r =
      Complex.I * (W.W (l ++ (H,φ)::(B,ψ)::r) - W.W (l ++ (B,ψ)::(H,φ)::r)) -
        W.W (l ++ (B,-partialLast 0 ψ)::r) := by
  rw [matrix,Fin.sum_univ_three]
  change Complex.I * W.W (l ++ [(H,φ),(B,ψ)] ++ r) +
    (-Complex.I) * W.W (l ++ [(B,ψ),(H,φ)] ++ r) +
    (-1:ℂ) * W.W (l ++ [(B,-partialLast 0 ψ)] ++ r) = _
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  ring

theorem charge_test (s : WordSystem M V) (hφ : HasCompactSupport ⇑φ) (hψ : HasCompactSupport ⇑ψ) :
    ChargeCheck W H B φ ψ ↔ ∀ l r,
      Complex.I * (W.W (l ++ (H,φ)::(B,ψ)::r) - W.W (l ++ (B,ψ)::(H,φ)::r)) =
        W.W (l ++ (B,-partialLast 0 ψ)::r) := by
  rw [ChargeCheck,(as_spectrum s).square_test (c := signs) s.locality (terms_compact H B hφ hψ)]
  simp only [charge_matrix,sub_eq_zero]

omit [CompleteSpace E] in
lemma defect_shift (s : WordSystem M V) (H B : L) (φ ψ : SpaceTest) (x : H4) :
    defect V H B (shiftTest x φ) (shiftTest x ψ) = M.shift x (defect V H B φ ψ) := by
  have hp : partialLast 0 (shiftTest x ψ) = shiftTest x (partialLast 0 ψ) :=
    shift_partial 0 x ψ
  simp [defect_apply,s.translate,shiftWord,hp,shift_negative]

end SpinGap.Pilot.Reeh
