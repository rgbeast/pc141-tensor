module

public import Windows
public import TensorWightman.Tubes

@[expose] public section

open scoped ContDiff

/-! The one-gap spectral argument on a dense family of product tests.
A translated block between two sets of smeared fields gives matrix
elements of the same multipliers on the Hilbert space. Vacuum subtraction
changes the vector in one such matrix element to its vacuum complement. -/
open Set MeasureTheory Filter Topology Metric
open scoped InnerProductSpace
namespace SpinGap.Insertion
open Profile Intervals Vacuum Diagonal Carriers
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {A : Resolution E} {o : State E}
abbrev Gap (n : ℕ) := Bundle n →L[ℝ] Four

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

export TensorWightman.Insertion (Bump)

namespace Bump
export TensorWightman.Insertion.Bump (mk)

export TensorWightman.Insertion.Bump (val support one growth apply apply_eq)
end Bump

export TensorWightman.Insertion (isolate extend_zero)

def matrix (A : Resolution E) (u v : E) (h : Bump) : ℂ :=
  ∫ x, ⟪A.ψ u x, h.val (A.momentum x) • A.ψ v x⟫_ℂ ∂A.μ

/-- A sum of product tests has a finite sum of Hilbert matrix elements
for every multiplier in this gap. The same pairs work for both flags. -/
def Products (A : Resolution E) (π : P →L[ℝ] Four) (W : Bool → SchwartzMap P ℂ →L[ℂ] ℂ)
    (slot : Bool → E → E) : Set (SchwartzMap P ℂ) :=
  {f | ∃ (r : ℕ) (u v : Fin r → E), ∀ h : Bump, ∀ b,
    W b (h.apply π f) = ∑ i, matrix A (u i) (slot b (v i)) h}

lemma forward_ae (A : Resolution E) : ∀ᵐ x ∂A.μ, forward (A.momentum x) := by
  filter_upwards [A.physical] with x hx
  have he := hx.future
  have hm := hx.cone
  rw [Polarization.mass2_eq] at hm
  simp only [forward,Resolution.momentum,Resolution.energy,Prod.norm_def,max_le_iff,
    norm_neg,Real.norm_eq_abs,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    nlinarith [sq_nonneg (A.p x 1),sq_nonneg (A.p x 2),sq_nonneg (A.p x 3)]

lemma internal_carrier {π : P →L[ℝ] Four} {W : SchwartzMap P ℂ →L[ℂ] ℂ}
    (d : Dense (Products A π (fun _ => W) (fun _ v => v))) :
    OnCompact (π ⁻¹' {p | forward p}) W := by
  apply extend_zero d W π (show IsClosed {p | forward p} from
    isClosed_le continuous_snd.norm continuous_fst)
  rintro h hh f ⟨r,u,v,ht⟩
  rw [ht h false]
  apply Finset.sum_eq_zero
  intro i _
  apply integral_eq_zero_of_ae
  filter_upwards [forward_ae A] with x hx
  rw [hh _ hx,zero_smul,inner_zero_right]
  rfl

lemma adjacent_carrier (hv : A.UniqueVacuum o) {π : P →L[ℝ] Four} {W : Bool → SchwartzMap P ℂ →L[ℂ] ℂ}
    (d : Dense (Products A π W o.slot)) :
    OnCompact (π ⁻¹' A.states) (W false - W true) := by
  apply extend_zero d _ π A.closed
  rintro h hh f ⟨r,u,v,ht⟩
  rw [sub_apply,ht,ht,sub_eq_zero]
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  filter_upwards [hv (v i),A.supported (v i),A.physical] with x hx hs hp
  change ⟪A.ψ (u i) x,h.val (A.momentum x) • A.ψ (v i) x⟫_ℂ =
    ⟪A.ψ (u i) x,h.val (A.momentum x) • A.ψ (o.P (v i)) x⟫_ℂ
  rw [hx]
  have he : 0 ≤ A.energy x := hp.future
  rcases he.eq_or_lt with hz|he
  · rw [ite_eq_left hz.symm]
  rw [ite_eq_right he.ne']
  by_cases h₀ : A.ψ (v i) x = 0
  · rw [h₀]
  rw [hh _ (hs he h₀),zero_smul,zero_smul]

export TensorWightman.Insertion (all_inter)

def left (n : ℕ) : Gap n :=
  (ContinuousLinearMap.snd ℝ Four Four).comp (ContinuousLinearMap.fst ℝ _ _)
def right (n : ℕ) : Gap n :=
  (ContinuousLinearMap.fst ℝ Four Four).comp (ContinuousLinearMap.fst ℝ _ _)
def inside (i : Fin n) : Gap n :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)

/-- Individual matrix-element identities before any centering or
spectral restriction on the adjacent or internal gaps. -/
structure Translated (A : Resolution E) (o : State E) (n : ℕ) where
  W : Bool → Bool → Dist n
  left_matrix : ∀ b, Dense (Products A (left n) (fun i => W i b) o.slot)
  right_matrix : ∀ b, Dense (Products A (right n) (W b) o.slot)
  internal_matrix : ∀ a b i, Dense (Products A (inside i) (fun _ => W a b) (fun _ v => v))

namespace Translated
variable (t : Translated A o n)

lemma internal (a b) : OnCompact {p : Bundle n | ∀ i, forward (p.2 i)} (t.W a b) := by
  let B := fun i : Fin n => (inside i) ⁻¹' {p | forward p}
  have hb (i) : IsClosed (B i) :=
    (show IsClosed {p | forward p} from
      isClosed_le continuous_snd.norm continuous_fst).preimage (inside i).continuous
  have h := all_inter Finset.univ hb (fun i => internal_carrier (t.internal_matrix a b i))
  simpa only [Finset.mem_univ,forall_true_left] using! h

lemma diff (a b c d) :
    OnCompact {p : Bundle n | ∀ i, forward (p.2 i)} (t.W a b - t.W c d) := by
  intro f hc hf
  rw [sub_apply,t.internal a b f hc hf,t.internal c d f hc hf,sub_zero]

def blocks (hu : A.UniqueVacuum o) (hb : A.Boosts) : Blocks (A.sector hb) n where
  W := t.W
  left b := compact_inter (adjacent_carrier hu (t.left_matrix b)) (t.diff false b true b)
    (A.closed.preimage (left n).continuous) (internal_closed n)
  right b := compact_inter (adjacent_carrier hu (t.right_matrix b)) (t.diff b false b true)
    (A.closed.preimage (right n).continuous) (internal_closed n)

end Translated
end
end SpinGap.Insertion

#print axioms SpinGap.Insertion.Bump.support
#print axioms SpinGap.Insertion.Bump.growth
#print axioms SpinGap.Insertion.isolate
#print axioms SpinGap.Insertion.extend_zero
#print axioms SpinGap.Insertion.internal_carrier
#print axioms SpinGap.Insertion.adjacent_carrier
#print axioms SpinGap.Insertion.Translated.internal
#print axioms SpinGap.Insertion.Translated.blocks
