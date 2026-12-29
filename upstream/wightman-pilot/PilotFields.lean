module

public import TensorWightman.Tests
public import PilotPolarization
public import PilotTwoPoint

@[expose] public section

/-! Finite contractions of Lorentz tensor components, with any number
of field species and any finite covariant rank for each. The only
covariance required as input concerns a real boost on a Schwartz test. -/

open Set Filter Topology
open scoped Real ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Fields
open Profile Pairing
open Tube (RawTest positive Points)

variable {Tag : Type} {r : Tag → ℕ}

export TensorWightman.QFT.Fields
  (Args Index weight act boost realBoost turn wick T X adj basis basis_weight boost_real
   wick_turn weight_diff unitVec LinearAction expand_lor expand_weight reflected)

def polar (W : Pair.Kernel (Index r)) (u v : Args r) : Dist 1 :=
  ∑ a : Fin (r u.1) → Fin 4, ∑ b : Fin (r v.1) → Fin 4,
    (weight u a * weight v b) • W ⟨u.1,a⟩ ⟨v.1,b⟩

variable {W : Pair.Kernel (Index r)}
lemma polar_apply (W : Pair.Kernel (Index r)) (u v : Args r) (f : RawTest 1) :
    polar W u v f = ∑ a : Fin (r u.1) → Fin 4, ∑ b : Fin (r v.1) → Fin 4,
      (weight u a * weight v b) * W ⟨u.1,a⟩ ⟨v.1,b⟩ f := by
  simp [polar,sum_apply]

lemma basis_polar (W : Pair.Kernel (Index r)) (a b : Index r) :
    polar W (basis a) (basis b) = W a b := by
  ext f
  rw [polar_apply]
  change (∑ i : Fin (r a.1) → Fin 4, ∑ j : Fin (r b.1) → Fin 4,
    weight (basis a) i * weight (basis b) j * W ⟨a.1,i⟩ ⟨b.1,j⟩ f) = _
  simp only [basis_weight,ite_mul,one_mul,zero_mul,mul_ite,mul_one,mul_zero]
  simp

lemma boost_inverse (d : Axis) (z : ℂ) (u : Args r) :
    boost d z (boost d (-z) u) = u := by
  simp [boost,act,Pol.lor_inverse]

lemma polar_diff (W : Pair.Kernel (Index r)) (d : Axis) (u v : Args r) (f : RawTest 1) :
    Differentiable ℂ (fun z => polar W (boost d z u) (boost d z v) f) := by
  simp only [polar_apply]
  refine Differentiable.fun_sum (u := (Finset.univ : Finset (Fin (r u.1) → Fin 4)))
    (A := fun a z => ∑ b : Fin (r v.1) → Fin 4, weight (boost d z u) a *
      weight (boost d z v) b * W ⟨u.1,a⟩ ⟨v.1,b⟩ f) ?_
  intro a _
  refine Differentiable.fun_sum (u := (Finset.univ : Finset (Fin (r v.1) → Fin 4)))
    (A := fun b z => weight (boost d z u) a * weight (boost d z v) b *
      W ⟨u.1,a⟩ ⟨v.1,b⟩ f) ?_
  intro b _
  exact ((weight_diff d u a).mul (weight_diff d v b)).mul (differentiable_const _)

private lemma rearrange {A B : Type} [Fintype A] [Fintype B]
    (S : A → A → ℂ) (U : B → B → ℂ) (K : A → B → ℂ) (u : A → ℂ) (v : B → ℂ) :
    (∑ a, ∑ b, (∑ i, u i * S i a) * (∑ j, v j * U j b) * K a b) =
      ∑ i, ∑ j, (u i * v j) * ∑ a, ∑ b, (S i a * U j b) * K a b := by
  simp only [Finset.sum_mul_sum]
  simp only [Finset.sum_mul,Finset.mul_sum]
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_
  ring

theorem expand_polar (W : Pair.Kernel (Index r)) {g : Pol.Vec → Pol.Vec}
    (hg : LinearAction g) (u v : Args r) (f : RawTest 1) :
    polar W (act g u) (act g v) f =
      ∑ a : Fin (r u.1) → Fin 4, ∑ b : Fin (r v.1) → Fin 4, (weight u a * weight v b) *
      polar W (act g (basis ⟨u.1,a⟩)) (act g (basis ⟨v.1,b⟩)) f := by
  simp only [polar_apply]
  conv_lhs =>
    arg 2; ext a; arg 2; ext b
    rw (config := { transparency := .default }) [expand_weight hg u a,expand_weight hg v b]
  exact rearrange
    (fun i => weight (act g (basis (r := r) ⟨u.1,i⟩)))
    (fun j => weight (act g (basis (r := r) ⟨v.1,j⟩)))
    (fun a b => W ⟨u.1,a⟩ ⟨v.1,b⟩ f) _ _

/-- Component version of the hypotheses. Real covariance is imposed
only on ordinary components. Locality uses the inverse transform of
a test supported in the spacelike region of real Minkowski space. -/
structure Inputs (W : Pair.Kernel (Index r)) : Prop where
  support : ∀ i j, Carriers.OnCompact (causal 1) (W i j)
  covariant : ∀ d (a : ℝ) i j (f : RawTest 1),
    W i j (pull (d.lift 1 a) f) =
    polar W (realBoost d a (basis i)) (realBoost d a (basis j)) f
  local_comm : ∀ i j (φ : SchwartzMap H4 ℂ), (∀ v ∈ tsupport φ, Tensor.Spacelike v) →
    W i j (Tensor.transform false φ) = W j i (Tensor.transform true φ)

theorem Inputs.data (h : Inputs W) : Pair.Data (polar W) boost where
  support := by
    intro i j f hc hz
    rw [polar_apply]
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
      rw [h.support _ _ f hc hz,mul_zero]
  inverse := boost_inverse
  labels := polar_diff W
  boost := by
    intro d a i j f
    rw [polar_apply,boost_real,boost_real,realBoost,expand_polar W (expand_lor d a)]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      congrArg _ (h.covariant d a _ _ f)
  local_comm := by
    intro i j φ hφ
    rw [polar_apply,polar_apply,Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    rw [h.local_comm _ _ φ hφ,mul_comm (weight i _)]

/-- Holomorphic continuation, with the Wick factor on every lower
time index. -/
def S (W : Pair.Kernel (Index r)) (v : Space3) (z : ℂ) (u w : Args r) :=
  Pair.continued (polar W) boost v z (wick u) (wick w)

theorem Inputs.analytic (h : Inputs W) (v : Space3) (u w : Args r) :
    AnalyticOnNhd ℂ (fun z => S W v z u w) (Pair.slit v) :=
  Pair.analytic h.data v (wick u) (wick w)

theorem Inputs.swap (h : Inputs W) {v : Space3} {z : ℂ} (hz : z ∈ Pair.slit v)
    (u w : Args r) : S W v z u w = S W (-v) (-z) w u :=
  Pair.swap h.data hz (wick u) (wick w)

theorem Inputs.spatial (h : Inputs W) {d : Axis} {v : Space3} {z : ℂ}
    (hz : z ∈ Tensor.strip (Tensor.longitudinal d v)) (u w : Args r) :
    S W v z u w = Pair.patch (polar W) boost d v z (wick u) (wick w) :=
  Pair.from_patch h.data hz _ _

end SpinGap.Pilot.Fields
