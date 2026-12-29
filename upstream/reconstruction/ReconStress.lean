module

public import ReconSystem
public import TensorWightman.Reconstruction

@[expose] public section

/-! Tensor covariance and stress identities with spectators on both
sides. All conditions are on labels and scalar vacuum values. -/
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Reconstruction
open Profile Last Last.Bochner Wightman
open Corr (SpaceTest)

variable {L : Type} [AddCommGroup L] [Module ℂ L]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {W : Functionals L} (V : Cyclic W.kernel E)
    {R : Labels L} {Tag : Type} {r : Tag → ℕ}
open Flux (Ix)
open Null (U entry)
open Fields (Index basis realBoost)

export TensorWightman.QFT.Reconstruction (Components)

namespace Components
export TensorWightman.QFT.Reconstruction.Components (mk)
end Components

structure TensorData (W : Functionals L) (R : Labels L) where
  T : Ix → Ix → L
  real : ∀ i j, W.A (T i j) = T i j
  boostLaw : ∀ b i j, R.onLabel (Frame.boostAt b) (T i j) =
    ∑ k, ∑ l, (↑(entry (Pilot.boost b (U i)) k * entry (Pilot.boost b (U j)) l) : ℂ) • T k l
  symmetry : ∀ i j (f : SpaceTest), HasCompactSupport ⇑f → ∀ l r : Words L,
    W.W (l ++ (T i j,f)::r) = W.W (l ++ (T j i,f)::r)
  divergence : ∀ j (f : SpaceTest), HasCompactSupport ⇑f → ∀ l r : Words L,
    (∑ i, (Polarization.sign i : ℂ) * W.W (l ++ (T i j,partialLast i f)::r)) = 0

namespace Cyclic
open TensorWightman.QFT.Reconstruction.Cyclic (vacuum)

lemma symmetric (A : TensorData W R) (i j : Ix) (f : SpaceTest) (hf : HasCompactSupport ⇑f) :
    V.field (A.T i j) f = V.field (A.T j i) f := by
  apply V.by_matrix
  intro l r
  simp only [V.act,V.value,V.gram]
  exact A.symmetry i j f hf _ _

lemma conserved (A : TensorData W R) (j : Ix) (f : SpaceTest) (hf : HasCompactSupport ⇑f)
    (u : V.domain) :
    (∑ i, (Polarization.sign i : ℂ) • V.field (A.T i j) (partialLast i f) u) = 0 := by
  have he : (∑ i, (Polarization.sign i : ℂ) • V.field (A.T i j) (partialLast i f)) = 0 := by
    apply V.by_matrix
    intro l r
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,V.act,Submodule.coe_sum,
      Submodule.coe_smul_of_tower,V.value,inner_sum,inner_smul_right,V.gram,
      LinearMap.zero_apply,Submodule.coe_zero,inner_zero_right]
    exact A.divergence j f hf _ _
  simpa only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.zero_apply] using!
    DFunLike.congr_fun he u

variable [CompleteSpace E]

abbrev components (h : Conditions W R) (C : Components W R r) : (V.fields h).Components r :=
  TensorWightman.QFT.Reconstruction.Cyclic.components V h C

def stress (h : Conditions W R) (A : TensorData W R) : (V.fields h).CompactStress where
  T := A.T
  real := A.real
  translation := fun x i j => R.onLabel_move x _
  boostLaw := by
    intro b i j
    rw [V.boost]
    exact A.boostLaw b i j
  symmetry := fun i j f hf v => DFunLike.congr_fun (V.symmetric A i j f hf) v
  divergence := V.conserved A

end Cyclic

end SpinGap.Pilot.Reconstruction
