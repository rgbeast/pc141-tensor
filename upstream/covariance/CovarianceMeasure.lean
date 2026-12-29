module

public import CovarianceJacobian

@[expose] public section

/-! Lorentz invariance of the scalar shell measure d³k / ((2π)³ 2E).
The integral identity applies to all complex integrands. -/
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

local instance dxHaar : dx.IsAddHaarMeasure := inferInstance

lemma density (hm : 0 < m) (g : Last.Proper) (k : Space3) :
    |(derivative m g k).det| * Shell.weight m (rotate m g k) = Shell.weight m k := by
  rw [jacobian hm,abs_of_pos (div_pos (energy_strict hm _) (energy_strict hm _)),
    weight_formula hm,weight_formula hm]
  have h := (energy_strict hm k).ne'
  have h' := (energy_strict hm (rotate m g k)).ne'
  field_simp

theorem integral_rotate (hm : 0 < m) (g : Last.Proper) (a : Space3 → ℂ) :
    (∫ k, a (rotate m g k) ∂σ m) = ∫ k, a k ∂σ m := by
  have hb := rotate_bijective m g
  have he := integral_image_eq_integral_abs_det_fderiv_smul
    (f := rotate m g) (f' := derivative m g) dx MeasurableSet.univ
    (fun k _ => (d_rotate hm g k).hasFDerivWithinAt) hb.1.injOn
    (fun k => (Shell.weight m k : ℂ) * a k)
  rw [Set.image_univ,hb.2.range_eq,Measure.restrict_univ] at he
  rw [Dynamics.shell_integral hm,Dynamics.shell_integral hm,he]
  apply integral_congr_ae
  filter_upwards with k
  rw [Complex.real_smul,← mul_assoc,← Complex.ofReal_mul,density hm]

theorem rotate_preserves (hm : 0 < m) (g : Last.Proper) :
    MeasurePreserving (rotate m g) (σ m) (σ m) := by
  refine ⟨(rotate_cont m g).measurable,?_⟩
  ext S hS
  have hs := (rotate_cont m g).measurable hS
  have hb := rotate_bijective m g
  have he := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (f := rotate m g) (f' := derivative m g) dx hs
    (fun k _ => (d_rotate hm g k).hasFDerivWithinAt) hb.1.injOn
    (fun k => ENNReal.ofReal (Shell.weight m k))
  rw [Set.image_preimage_eq _ hb.2] at he
  rw [Measure.map_apply (rotate_cont m g).measurable hS,
    σ,Shell.shell,withDensity_apply _ hs,withDensity_apply _ hS,he]
  apply lintegral_congr
  intro k
  rw [← ENNReal.ofReal_mul (abs_nonneg _),density hm]

end SpinGap.Pilot.Covariance
