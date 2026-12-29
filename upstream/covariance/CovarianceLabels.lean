module

public import CovarianceBlend

@[expose] public section

/-! The scalar and the ordered tensor labels carry the direct sum
of the trivial representation and the tensor square of the defining one. -/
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

def generator (g : Last.Proper) : Channel → Label
  | none => φ
  | some (i,j) => blend T (linear g (U i)) (linear g (U j))

def transform (g : Last.Proper) : Label →ₗ[ℂ] Label where
  toFun a := ∑ i, a i • generator g i
  map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intros; simp [mul_smul,Finset.smul_sum]

lemma transform_basis (g : Last.Proper) (i : Channel) : transform g (basis i) = generator g i := by
  change (∑ j, basis i j • generator g j) = _
  simp only [basis,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

lemma transform_scalar (g : Last.Proper) : transform g φ = φ := transform_basis _ _

lemma transform_tensor (g : Last.Proper) (i j : Ix) :
    transform g (T i j) = blend T (linear g (U i)) (linear g (U j)) := transform_basis _ _

lemma transform_blend (g : Last.Proper) (u v : Four) :
    transform g (blend T u v) = blend T (linear g u) (linear g v) := by
  rw [← blend_action,complex_blend T u v,map_sum]
  simp only [map_sum,_root_.map_smul,transform_tensor]
  rw [complex_blend (fun i j => blend T (linear g (U i)) (linear g (U j)))]

lemma transform_ext {P Q : Label →ₗ[ℂ] Label}
    (h₀ : P φ = Q φ) (h₂ : ∀ i j, P (T i j) = Q (T i j)) : P = Q := by
  apply LinearMap.ext
  intro c
  rw [← Fock.expansion c,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [_root_.map_smul,_root_.map_smul]
  rcases i with _|⟨i,j⟩
  · exact congrArg (c none • ·) h₀
  · exact congrArg (c (some (i,j)) • ·) (h₂ i j)

theorem transform_mul (g h : Last.Proper) :
    transform (Frame.mulLin g h) = (transform g).comp (transform h) := by
  apply transform_ext
  · simp only [LinearMap.comp_apply,transform_scalar]
  intro i j
  simp only [LinearMap.comp_apply,transform_tensor,transform_blend,linear_mul]

theorem transform_one : transform Frame.idLin = LinearMap.id := by
  apply transform_ext
  · exact transform_scalar _
  intro i j
  rw [transform_tensor,linear_one,linear_one,blend_axes]
  rfl

def rep (g : Last.Proper) : Label ≃ₗ[ℂ] Label where
  toLinearMap := transform g
  invFun := transform (back g)
  left_inv := by
    intro c
    have he : Frame.mulLin (back g) g = Frame.idLin := Subtype.ext (inv_mul_cancel g.val)
    change (transform (back g)).comp (transform g) c = c
    rw [← transform_mul,he,transform_one]
    rfl
  right_inv := by
    intro c
    have he : Frame.mulLin g (back g) = Frame.idLin := Subtype.ext (mul_inv_cancel g.val)
    change (transform g).comp (transform (back g)) c = c
    rw [← transform_mul,he,transform_one]
    rfl

def labels : Labels Label where
  transform := rep
  product g h c := DFunLike.congr_fun (transform_mul g h) c

end SpinGap.Pilot.Covariance
