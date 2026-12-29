module

public import CovariancePairs
public import CovarianceComponents

@[expose] public section

/-! Covariance at each insertion. The proof is linear in the component
label and works on the common finite domain. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Covariance
open Profile Last Last.Bochner
open Shell Fock Reconstruction
open Corr (SpaceTest)
open Flux (Ix)
variable {n : ℕ} {u v : Fock.State} {A B : Fock.Kernel} {m : ℝ} {k p : Space3} {g : Last.Proper} {L : Lorentz}
    {f : SpaceTest} {c : Label} {l r : Words Label}
open Null (U entry U_entry entry_smul entry_add)

lemma act_sum {I : Type} [Fintype I] (b : I → ℂ) (a : I → Label) (m : ℝ)
    (f : SpaceTest) (u : Fock.State) (l : Fock.Momenta) :
    act m (∑ i, b i • a i) f u l = ∑ i, b i * act m (a i) f u l := by
  simp only [act,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

lemma transform_sum (g : Last.Proper) (i j : Ix) :
    transform g (T i j) = ∑ d, coeff g i j d • T d.1 d.2 := by
  rw [transform_tensor,complex_blend,Fintype.sum_prod_type]
  rfl

lemma tensor_match (hm : 0 < m) (h : Matches m g u v) (hv : Good v) (f : SpaceTest) (i j : Ix) :
    Matches m g (tensor m i j f u) (act m (transform g (T i j)) (test g f) v) := by
  intro l
  rw [transform_sum,act_sum]
  have he (i j : Ix) : act m (T i j) (test g f) v = tensor m i j (test g f) v := by
    rw [T,act_basis]; rfl
  simp only [he,tensor,mul_add,mul_left_comm (coeff _ _ _ _) (2:ℂ)⁻¹,
    Finset.sum_add_distrib,← Finset.mul_sum,pair_out i j f h,pair_in i j f h hv hm,
    pair_mixed i j f h hv hm]

lemma channel_match (hm : 0 < m) (h : Matches m g u v) (hv : Good v) (f : SpaceTest)
    (d : Channel) : Matches m g (channel m d f u) (act m (generator g d) (test g f) v) := by
  rcases d with _|⟨i,j⟩
  · rw [generator,φ,act_basis]
    exact field_match hm h f
  · rw [generator,← transform_tensor]
    exact tensor_match hm h hv f i j

theorem act_match (hm : 0 < m) (h : Matches m g u v) (hv : Good v) (f : SpaceTest) (c : Label) :
    Matches m g (act m c f u) (act m (transform g c) (test g f) v) := by
  intro l
  change act m (∑ i, c i • generator g i) (test g f) v (send m g l) = _
  rw [act_sum]
  exact Finset.sum_congr rfl fun d _ => congrArg (c d * ·) (channel_match hm h hv f d l)

end SpinGap.Pilot.Covariance
