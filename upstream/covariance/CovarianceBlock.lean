module

public import DynamicsMain

@[expose] public section

/-! Block triangular determinants in time-first coordinates. -/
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

abbrev Map4 := Four →L[ℝ] Four
abbrev Map3 := Space3 →L[ℝ] Space3

lemma block_det (A : Map4) (D : Map3) (hd : ∀ k : Space3, (A (0,k)).2 = D k)
    (h : (∀ k : Space3, (A (0,k)).1 = 0) ∨ (A (1,0)).2 = 0) :
    A.det = (A (1,0)).1 * D.det := by
  classical
  let b := Module.Basis.singleton Unit ℝ
  let d := Module.Free.chooseBasis ℝ Space3
  let I := Module.Free.ChooseBasisIndex ℝ Space3
  let P : Matrix Unit Unit ℝ := fun _ _ => (A (1,0)).1
  let Q : Matrix Unit I ℝ := fun _ j => (A (0,d j)).1
  let R : Matrix I Unit ℝ := fun i _ => d.repr (A (1,0)).2 i
  let T := LinearMap.toMatrix d d D.toLinearMap
  have e : LinearMap.toMatrix (b.prod d) (b.prod d) A.toLinearMap = Matrix.fromBlocks P Q R T := by
    ext (i|i) (j|j) <;>
      simp [LinearMap.toMatrix_apply,Module.Basis.prod_apply,b,Module.Basis.prod_repr_inl,Module.Basis.prod_repr_inr,
        P,Q,R,T,hd] <;> try rfl
    exact (LinearMap.toMatrix_apply d d D.toLinearMap _ _).symm
  change LinearMap.det A.toLinearMap = (A (1,0)).1 * LinearMap.det D.toLinearMap
  rw [← LinearMap.det_toMatrix (b.prod d),e,← LinearMap.det_toMatrix d]
  have hp : P.det = (A (1,0)).1 := by rw [Matrix.det_unique]
  rcases h with h|h
  · have hq : Q = 0 := by ext _i j; exact h (d j)
    rw [hq,Matrix.det_fromBlocks_zero₁₂,hp]
  · have hr : R = 0 := by ext i j; simp [R,h]
    rw [hr,Matrix.det_fromBlocks_zero₂₁,hp]

lemma det_comp (F G : Map4) : (F.comp G).det = F.det * G.det :=
  map_mul LinearMap.det F.toLinearMap G.toLinearMap

lemma det_negative_ne : (-(ContinuousLinearMap.id ℝ Space3)).det ≠ 0 := by
  have e : (-(ContinuousLinearMap.id ℝ Space3)).det =
      (-1:ℝ)^Module.finrank ℝ Space3 := by
    change LinearMap.det (-(1 : Space3 →ₗ[ℝ] Space3)) = _
    rw [← neg_one_smul ℝ (1 : Space3 →ₗ[ℝ] Space3),LinearMap.det_smul,map_one,mul_one]
  rw [e]
  exact pow_ne_zero _ (by norm_num)

end SpinGap.Pilot.Covariance
