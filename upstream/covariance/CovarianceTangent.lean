module

public import CovarianceAction

@[expose] public section

/-! The differential of the massive shell parametrization is tangent
to the Minkowski quadric. No derivative of the Lorentz group is needed. -/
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

abbrev Tangent := Space3 →L[ℝ] Four

lemma energy_strict (hm : 0 < m) (k : Space3) : 0 < FreeScalar.energy m k :=
  hm.trans_le (FreeScalar.energy_floor _ _)

lemma d_four (hm : 0 < m) (k : Space3) :
    ∃ D : Tangent, HasFDerivAt (four m) D k ∧
    (∀ v, (D v).2 = -v) ∧ ∀ v, mink (D v) (four m k) = 0 := by
  have h := hasFDerivAt_id (𝕜 := ℝ) k
  have a := h.fst
  have b := h.snd.fst
  have c := h.snd.snd
  have hs := (((a.mul a).add (b.mul b)).add (c.mul c)).const_add (m^2)
  have hp : 0 < m^2 + Spectrum.sq k := add_pos_of_pos_of_nonneg (sq_pos_of_pos hm)
    (Spectrum.sq_nonneg _)
  have he := hs.sqrt hp.ne'
  refine ⟨_,he.prodMk h.neg,fun _ => rfl,fun v => ?_⟩
  have hh := (Real.sqrt_pos.mpr hp).ne'
  simp only [four,FreeScalar.energy,mink,ContinuousLinearMap.prod_apply,smul_apply,
    add_apply,neg_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',ContinuousLinearMap.id_apply,
    id_eq,Pi.mul_apply,Pi.add_apply,smul_eq_mul,Pairing.dot,Prod.fst_neg,Prod.snd_neg,Spectrum.sq] at hh ⊢
  field_simp
  ring

def tangent (m : ℝ) (k : Space3) := fderiv ℝ (four m) k

lemma tangent_spec (hm : 0 < m) (k : Space3) :
    HasFDerivAt (four m) (tangent m k) k ∧
    (∀ v, (tangent m k v).2 = -v) ∧ ∀ v, mink (tangent m k v) (four m k) = 0 := by
  obtain ⟨D,hD,h₁,h₂⟩ := d_four hm k
  unfold tangent
  rw [hD.fderiv]
  exact ⟨hD,h₁,h₂⟩

def derivative (m : ℝ) (g : Last.Proper) (k : Space3) : Map3 :=
  -((ContinuousLinearMap.snd ℝ ℝ Space3).comp ((linear g).comp (tangent m k)))

lemma d_rotate (hm : 0 < m) (g : Last.Proper) (k : Space3) :
    HasFDerivAt (rotate m g) (derivative m g k) k :=
  (((linear g).hasFDerivAt.comp k (tangent_spec hm k).1).snd).neg

end SpinGap.Pilot.Covariance
