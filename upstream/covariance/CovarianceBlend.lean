module

public import CovarianceAction

@[expose] public section

/-! Bilinear evaluation of a tensor at two real four-vectors.
The same identities apply to field labels and to vertex values. -/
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

variable {X : Type} [AddCommGroup X] [Module ℝ X]

lemma expand_four (p : Four) : ∑ i, entry p i • U i = p := by
  simpa only [Null.unit_eq] using! TensorWightman.QFT.TensorLabels.expand_real p

lemma bilinear_of_axes (G : Four →ₗ[ℝ] Four →ₗ[ℝ] X) (u v : Four) :
    blend (fun i j => G (U i) (U j)) u v = G u v := by
  conv => rhs; rw [← expand_four u,← expand_four v]
  simp only [blend_apply,map_sum,_root_.map_smul,LinearMap.sum_apply,LinearMap.smul_apply,Finset.smul_sum,
    mul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact smul_comm _ _ _

lemma blend_action (J : Ix → Ix → X) (g : Last.Proper) (u v : Four) :
    blend (fun i j => blend J (linear g (U i)) (linear g (U j))) u v =
      blend J (linear g u) (linear g v) := by
  exact bilinear_of_axes ((blend J).compl₁₂ (linear g).toLinearMap (linear g).toLinearMap) u v

lemma complex_blend {Y : Type} [AddCommGroup Y] [Module ℂ Y] [Module ℝ Y]
    [IsScalarTower ℝ ℂ Y] (J : Ix → Ix → Y) (u v : Four) :
    blend J u v = ∑ i, ∑ j, (↑(entry u i * entry v j) : ℂ) • J i j := by
  rw [blend_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    (IsScalarTower.algebraMap_smul ℂ (entry u i * entry v j) (J i j)).symm

end SpinGap.Pilot.Covariance
