module

public import WardUniform
public import TensorWightman.Reconstruction

@[expose] public section

open scoped ContDiff

/-! Equality of all polynomial matrix elements suffices on an arbitrary
common invariant field domain. No boundedness of the fields is used. -/
open MeasureTheory Set Filter Topology Function
open scoped Real InnerProductSpace
noncomputable section
namespace SpinGap.Pilot.Wightman.FieldsOn
open TensorWightman.QFT.Wightman.FieldsOn (polynomial vacuumWord)
open Profile Tube ChargeBoundary Multi
open Fields (Args)
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {d : Last.Data E}
    {F : FieldsOn d L} {A : F.CompactStress} {Tag Other : Type} {r : Tag → ℕ} {rank : Other → ℕ}
    {M : Multiplet F.system rank} {i : Fin n} {u : Fin n → Args rank} {q : Points n}
    {a : Four} {b : Space3 → ℝ} {hb : ContDiff ℝ ∞ b} {hk : HasCompactSupport b} {R : ℝ}

open scoped ComplexConjugate
open Corr (SpaceTest)

lemma polynomial_ext (F : FieldsOn d L) {v w : E}
    (h : ∀ l, ⟪(F.polynomial l : E),v⟫_ℂ = ⟪(F.polynomial l : E),w⟫_ℂ) : v = w := by
  apply Products.ext (D := F.core) F.cyclic
  apply F.induction_core (fun x => ⟪(x : E),v⟫_ℂ = ⟪(x : E),w⟫_ℂ) h
  · simp
  · intro x y hx hy
    simp only [Submodule.coe_add,inner_add_left,hx,hy]
  · intro c x hx
    simp only [Submodule.coe_smul_of_tower,inner_smul_left,hx]

lemma move_field (F : FieldsOn d L) (B : L) (ψ : SpaceTest) (u v : F.domain) :
    ⟪(u : E),(F.field B ψ v : E)⟫_ℂ =
      ⟪(F.field (F.adjointLabel B) (Corr.adj ψ) u : E),(v : E)⟫_ℂ := by
  rw [← inner_conj_symm,F.adjoint,inner_conj_symm]

def chargeAction (A : F.CompactStress) (B : L) (φ ψ : SpaceTest) (v : F.domain) :=
  Complex.I • (F.field (A.T 0 0) φ (F.field B ψ v) - F.field B ψ (F.field (A.T 0 0) φ v))

def chargeAdjoint (A : F.CompactStress) (B : L) (φ ψ : SpaceTest) (u : F.domain) :=
  conj Complex.I •
    (F.field (F.adjointLabel B) (Corr.adj ψ)
      (F.field (F.adjointLabel (A.T 0 0)) (Corr.adj φ) u) -
     F.field (F.adjointLabel (A.T 0 0)) (Corr.adj φ)
      (F.field (F.adjointLabel B) (Corr.adj ψ) u))

lemma charge_adjoint (A : F.CompactStress) (B : L) (φ ψ : SpaceTest) (u v : F.domain) :
    ⟪(u : E),(chargeAction A B φ ψ v : E)⟫_ℂ =
      ⟪(chargeAdjoint A B φ ψ u : E),(v : E)⟫_ℂ := by
  simp only [chargeAction,chargeAdjoint,Submodule.coe_smul_of_tower,Submodule.coe_sub,
    inner_smul_right,inner_smul_left,inner_sub_right,inner_sub_left,starRingEnd_self_apply]
  rw [F.move_field,F.move_field,F.move_field,F.move_field]

/-- The test equation with arbitrary further field products on both sides. -/
def vacuumCommutator (A : F.CompactStress) (B : L) (φ ψ : SpaceTest) :=
  ∀ l r : List (L × SpaceTest),
    Complex.I * (F.vacuumWord (l ++ (A.T 0 0,φ) :: (B,ψ) :: r) -
      F.vacuumWord (l ++ (B,ψ) :: (A.T 0 0,φ) :: r)) =
    F.vacuumWord (l ++ (B,-partialLast 0 ψ) :: r)

lemma polynomial_matrix {B : L} {φ ψ : SpaceTest}
    (h : vacuumCommutator A B φ ψ) (l r : List (L × SpaceTest)) :
    ⟪(F.polynomial l : E),(chargeAction A B φ ψ (F.polynomial r) : E)⟫_ℂ =
    ⟪(F.polynomial l : E),(F.field B (-partialLast 0 ψ) (F.polynomial r) : E)⟫_ℂ := by
  have he := h (F.adjointList l) r
  simp only [vacuumWord,← F.move_left] at he
  simp only [chargeAction,Submodule.coe_smul_of_tower,Submodule.coe_sub,
    inner_smul_right,inner_sub_right]
  exact he

theorem implements_of_vacuum {B : L} {φ ψ : SpaceTest}
    (h : vacuumCommutator A B φ ψ) (v : F.domain) : implements A B φ ψ v := by
  change chargeAction A B φ ψ v = _
  apply Subtype.ext
  apply F.polynomial_ext
  intro l
  let w := F.polynomial l
  have he : (chargeAdjoint A B φ ψ w : E) =
      (F.field (F.adjointLabel B) (Corr.adj (-partialLast 0 ψ)) w : E) := by
    apply F.polynomial_ext
    intro r
    have hm := polynomial_matrix h l r
    rw [charge_adjoint,F.move_field] at hm
    rw [← inner_conj_symm,← inner_conj_symm (F.polynomial r : E)]
    exact congrArg (starRingEnd ℂ) hm
  rw [charge_adjoint,F.move_field,he]

def prefixMap (F : FieldsOn d L) :
    List (L × SpaceTest) → F.domain →ₗ[ℂ] F.domain
  | [] => LinearMap.id
  | (i,f) :: l => (F.field i f).comp (F.prefixMap l)

lemma prefix_apply (F : FieldsOn d L) (l r : List (L × SpaceTest)) :
    F.prefixMap l (F.polynomial r) = F.polynomial (l ++ r) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rcases x with ⟨i,f⟩
    rw [prefixMap,LinearMap.comp_apply,ih]
    rfl

theorem vacuum_iff {B : L} {φ ψ : SpaceTest} :
    vacuumCommutator A B φ ψ ↔ ∀ v : F.domain, implements A B φ ψ v := by
  refine ⟨implements_of_vacuum,?_⟩
  intro h l r
  have he := congrArg (F.prefixMap l) (h (F.polynomial r))
  change F.prefixMap l (Complex.I •
      (F.polynomial ((A.T 0 0,φ) :: (B,ψ) :: r) -
       F.polynomial ((B,ψ) :: (A.T 0 0,φ) :: r))) =
    F.prefixMap l (F.polynomial ((B,-partialLast 0 ψ) :: r)) at he
  rw [_root_.map_smul,map_sub,F.prefix_apply,F.prefix_apply,F.prefix_apply] at he
  have hm := congrArg (fun v : F.domain => ⟪d.o.Ω,(v : E)⟫_ℂ) he
  simp only [Submodule.coe_smul_of_tower,Submodule.coe_sub,inner_smul_right,
    inner_sub_right] at hm
  exact hm

end SpinGap.Pilot.Wightman.FieldsOn
