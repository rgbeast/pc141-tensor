module

public import PilotNullProjection
public import TensorWightman.Fields
public import TensorWightman.VectorAction

@[expose] public section

/-! Contract the projected stress components with real four-vectors.
Verify symmetry, conservation and the finite real Lorentz action. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot
open Profile
open Flux (Ix)
open Modulation (Test)
open Fields (Index Args)
open Source (light light_meas)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {s : Spectral E} {I Tag : Type} {r : Tag → ℕ}
open Stress (System rank label)
open Lie (J K coord dir axis flow)

namespace Null

abbrev Choices := Fin 2 → Fin 4
def entry (u : Four) : Fin 4 → ℝ := (coords u).ofLp
def V (u : Four) : Pol.Vec := TensorWightman.QFT.TensorLabels.realVec u
def pair (u v : Four) : Args rank := ⟨(),![V u,V v]⟩
def idx (a : Choices) : Index rank := ⟨(),a⟩
export TensorWightman.QFT.Null (U)

lemma entry_eq (u : Four) : entry u = ![u.1,u.2.1,u.2.2.1,u.2.2.2] := rfl

lemma U_entry (i j : Ix) : entry (U i) j = if i = j then 1 else 0 :=
  Flux.axis_coord i j

lemma unit_eq (i : Ix) : TensorWightman.QFT.TensorLabels.unit i = U i := by
  apply coords.injective
  rw [TensorWightman.QFT.TensorLabels.unit,coords.apply_symm_apply]
  ext j
  change _ = entry (U i) j
  rw [U_entry]
  by_cases h : i = j <;> simp [h,eq_comm]

/-- Every proper Lorentz transformation acts by the same real matrix
on the coordinate axes and on the complex vector labels. -/
lemma vector_entry (a : Last.Proper) (i j : Ix) :
    TensorWightman.QFT.TensorLabels.vector a (Fields.unitVec i) j =
      (entry (Last.out a.val.val (U i)) j : ℂ) := by
  rw [TensorWightman.QFT.TensorLabels.apply_unit,TensorWightman.QFT.TensorLabels.column,unit_eq]
  rfl

lemma entry_lower (p : Four) (i : Ix) :
    entry p i = Polarization.sign i * KL.lower p i := by
  fin_cases i <;> simp [entry_eq,Polarization.sign,KL.lower]

export TensorWightman.QFT.Null (mink_U)

lemma entry_add (u v : Four) (i : Ix) : entry (u+v) i = entry u i + entry v i :=
  congrArg (fun p : H4 => p i) (map_add coords u v)

lemma entry_smul (r : ℝ) (u : Four) (i : Ix) : entry (r • u) i = r * entry u i :=
  congrArg (fun p : H4 => p i) (_root_.map_smul coords r u)

lemma pair_weight (u v : Four) (a : Choices) :
    Fields.weight (pair u v) a = ↑(entry u (a 0) * entry v (a 1)) := by
  rw [Complex.ofReal_mul]
  exact Fin.prod_univ_two (fun k : Fin 2 => ![V u,V v] k (a k))

def bij : (Ix × Ix) ≃ Choices where
  toFun p := ![p.1,p.2]
  invFun a := (a 0,a 1)
  left_inv _ := rfl
  right_inv a := by funext i; fin_cases i <;> rfl

lemma label_eq (a : Choices) : idx a = label (a 0) (a 1) :=
  congrArg idx (bij.apply_symm_apply a).symm

end Null

namespace Covariance
open Null (U entry U_entry entry_smul entry_add)
variable {X : Type} [AddCommGroup X] [Module ℝ X]

/-- A real bilinear map from its components, for both stresses and field labels. -/
def blend (J : Ix → Ix → X) : Four →ₗ[ℝ] Four →ₗ[ℝ] X :=
  LinearMap.mk₂ ℝ (fun u v : Four => ∑ i, ∑ j, (entry u i * entry v j) • J i j)
    (by intro u v w; simp only [entry_add,add_mul,add_smul,Finset.sum_add_distrib])
    (by intro a u v; simp only [entry_smul,mul_assoc,mul_smul,Finset.smul_sum])
    (by intro u v w; simp only [entry_add,mul_add,add_smul,Finset.sum_add_distrib])
    (by intro a u v; simp only [entry_smul,Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [mul_left_comm,mul_smul])

lemma blend_apply (J : Ix → Ix → X) (u v : Four) :
    blend J u v = ∑ i, ∑ j, (entry u i * entry v j) • J i j := rfl

lemma blend_axes (J : Ix → Ix → X) (i j : Ix) : blend J (U i) (U j) = J i j := by
  simp [blend_apply,U_entry,mul_ite,ite_smul]

end Covariance

namespace Null
variable (O : System s)
def A (x : (F s).X) (i j : Ix) := (F s).amplitude (Stress.D O i j) x

def t (x : (F s).X) : Lie.Tensor := Covariance.blend (A O x)

lemma t_apply (x : (F s).X) (u v : Four) :
    t O x u v = ∑ i, ∑ j, (entry u i * entry v j) • A O x i j := rfl

lemma t_U (x : (F s).X) (i j : Ix) : t O x (U i) (U j) = A O x i j :=
  Covariance.blend_axes (A O x) i j

lemma t_e (x : (F s).X) : t O x Lie.e Lie.e = A O x 0 0 := t_U O x 0 0

lemma t_choices (x : (F s).X) (u v : Four) :
    t O x u v = ∑ a : Choices, Fields.weight (pair u v) a *
      (F s).amplitude (O.vectors.D (idx a)) x := by
  rw [← bij.sum_comp,Fintype.sum_prod_type,t_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [pair_weight,Complex.real_smul]
  rfl

theorem transverse (hs : Stress.symmetric O) (hc : Stress.conserved O) :
    ∀ᵐ x ∂μ s, Lie.transverse ((F s).momentum x) (t O x) := by
  filter_upwards [ae_restrict_of_ae (Source.conserved (F s) s.coefficients s.positive
    (Stress.laws O hs hc))] with x hx
  constructor
  · intro u v
    rw [t_apply,t_apply,Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [A,A,hs j i,mul_comm]
  · intro v
    rw [t_apply,Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    have he : (∑ i, ↑(entry ((F s).momentum x) i) * A O x i j) = 0 := by
      simp only [entry_lower,Complex.ofReal_mul]
      exact hx j
    rw [← mul_zero (↑(entry v j):ℂ),← he,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.real_smul,Complex.ofReal_mul]
    ring

lemma proj (i : J) (u : Four) :
    Pol.proj (axis i) (V u) = ↑(coord i u) := by
  change Pol.proj (axis i) (fun j => ↑(entry u j)) = _
  simp [Pol.proj,axis,coord,entry_eq,Pairing.dot]

end Null

namespace Full
open Null

/-- The tensor representation uses the opposite rapidity to the boost of a real vector. -/
lemma vector (d : Axis) (a : ℝ) (u : Four) :
    Pol.realLor d (-a) (Null.V u) = Null.V (boost (d.param a) u) := by
  have h := (TensorWightman.QFT.TensorLabels.boost_real d (-a) u).symm
  have hn : -d.param (-a) = d.param a := by simp [Axis.param]
  rw [hn] at h
  exact h

lemma pair_real (d : Axis) (a : ℝ) (u v : Four) :
    Fields.realBoost d (-a) (pair u v) =
      pair (boost (d.param a) u) (boost (d.param a) v) := by
  unfold Fields.realBoost Fields.act pair
  congr 1
  funext k
  change Fin 2 at k
  fin_cases k <;> exact vector _ _ _

end Full

namespace Null

lemma vector_flow (i : J) (a : ℝ) (u : Four) :
    Pol.realLor (axis i) (-a) (V u) = V (flow i a u) :=
  Full.vector (axis i) a u

lemma pair_flow (i : J) (a : ℝ) (u v : Four) :
    Fields.realBoost (axis i) (-a) (pair u v) = pair (flow i a u) (flow i a v) :=
  Full.pair_real (axis i) a u v

lemma change_variables (i : J) (a : ℝ) (p : Four) :
    (axis i).lift 1 (-a) (Corr.down p) = Corr.down (flow i a p) := by
  rw [Corr.down_lift,Lie.param_neg,neg_neg]
  rfl

end Null
end SpinGap.Pilot
