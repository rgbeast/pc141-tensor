module

public import CovarianceAdjoint
public import TensorWightman.VectorAction

@[expose] public section

/-! A spanning Wightman component family with one scalar species
and one rank-two species. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Covariance
open Profile Last Last.Bochner
open Shell Fock Reconstruction
open Corr (SpaceTest)
open Flux (Ix)
variable {n : ℕ} {u v : Fock.State} {A B : Fock.Kernel} {m : ℝ} {k p : Space3} {g h : Last.Proper} {L : Lorentz}
    {f : SpaceTest} {c : Label} {l r : Words Label}
open Null (U entry U_entry entry_smul entry_add)

open Fields (Index realBoost)
open Wightman (contract)

def ranks : Bool → ℕ
  | false => 0
  | true => 2

def components : Index ranks → Label
  | ⟨false,_⟩ => φ
  | ⟨true,a⟩ => T (a (0:Fin 2)) (a (1:Fin 2))

lemma component_real (a : Index ranks) : Fock.adj (components a) = components a := by
  rcases a with ⟨_|_,i⟩ <;> exact adj_basis _

lemma component_span : Submodule.span ℂ (range components) = ⊤ := by
  apply top_unique
  rw [← basis_span]
  apply Submodule.span_mono
  rintro _ ⟨_|⟨i,j⟩,rfl⟩
  · exact ⟨⟨false,fun _ => 0⟩,rfl⟩
  · exact ⟨⟨true,![i,j]⟩,rfl⟩

open TensorWightman.QFT.TensorLabels (vector vector_boost)

/-- The same rank-zero and rank-two calculation gives the action for all
proper orthochronous frames, hence also the earlier boost criterion. -/
theorem component_action (a : Last.Proper) (s : Index ranks) :
    labels.transform a (components s) =
      contract components (Fields.act (vector a) (Fields.basis s)) := by
  rcases s with ⟨_|_,i⟩
  · change transform a φ =
      (∑ j : Fin 0 → Ix, (∏ k : Fin 0, vector a (Fields.unitVec (i k)) (j k)) • φ)
    erw [transform_scalar]
    simp
  · change Fin 2 → Ix at i
    change transform a (T (i 0) (i 1)) =
      (∑ j : Null.Choices,
        (∏ k : Fin 2, vector a (Fields.unitVec (i k)) (j k)) • T (j 0) (j 1))
    erw [transform_tensor,complex_blend,← Null.bij.sum_comp,Fintype.sum_prod_type]
    simp only [Fin.prod_univ_two,Null.vector_entry,Complex.ofReal_mul]
    rfl

lemma component_boost (a : Axis) (t : ℝ) (s : Index ranks) :
    labels.onLabel (Frame.boostAt (-a.param t)) (components s) =
      contract components (realBoost a t (Fields.basis s)) := by
  rw [realBoost,← vector_boost]
  exact component_action _ _

lemma scalar_contract (a : Axis) (t : ℝ) (s : Fin (ranks false) → Ix) :
    contract components (realBoost a t (Fields.basis ⟨false,s⟩)) = φ :=
  (component_boost a t ⟨false,s⟩).symm.trans (transform_scalar _)

lemma pair_contract (a : Axis) (t : ℝ) (s : Fin 2 → Ix) :
    contract components (realBoost a t (Fields.basis (r := ranks) ⟨true,s⟩)) =
    labels.onLabel (Frame.boostAt (-a.param t)) (T (s 0) (s 1)) :=
  (component_boost a t ⟨true,s⟩).symm

def multiplet (m : ℝ) : Reconstruction.Components (Fock.data m) labels ranks where
  C := components
  hermitian := component_real
  boosts := component_boost
  span := component_span

end SpinGap.Pilot.Covariance
