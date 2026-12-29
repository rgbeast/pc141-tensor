module

public import ShellPoint
public import TensorWightman.Coordinates

@[expose] public section

/-! Identify the two Fourier conventions, including the permutation of
coordinates, momentum signs, and the normalization of derivatives. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Shell
open TensorWightman.QFT.Wightman.System (smear)
open Profile Last Last.Bochner
open Spectrum Pairing FreeScalar
open Flux (Ix)
open Polarization (mass2 mass2_eq)
variable {m b : ℝ}

open Wightman Wightman.FieldsOn Reeh
open Corr (SpaceTest)

def turn : H4 ≃ₗᵢ[ℝ] H4 := TensorWightman.QFT.JointVacuum.orderedIsometry

lemma response_smear (q : H4) (f : Modulation.Test) :
    response q (smear f) = f (mom q) := by
  have he := Corr.forward_apply (Corr.fromMom f) (mom q)
  rw [Corr.left] at he
  rw [response_apply,he]
  have hp := turn.measurePreserving
  have hc : Continuous (fun x => Corr.fromMom f x * character (coords.symm x) (mom q)) := by
    have h := (Corr.fromMom f).continuous
    unfold character mink dot
    fun_prop
  conv_rhs => rw [← hp.map_eq,integral_map hp.measurable.aemeasurable hc.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with x
  change _ * wave x q = Corr.fromMom f (ordered x) * character (coords.symm (ordered x)) (mom q)
  congr 1
  obtain ⟨z,rfl⟩ := pos.surjective x
  rw [Last.wave,pairing,character]
  simp [ordered]

lemma response_partial (q : H4) (i : Ix) (f : SpaceTest) :
    response q (partialLast i f) =
      -Complex.I * response q f * (KL.lower (mom q) i : ℂ) := by
  obtain ⟨g,rfl⟩ := TensorWightman.QFT.Wightman.System.onto f
  have he : partialLast i (smear g) =
      (-Complex.I) • smear (Source.times i g) := by
    simp only [smear,ContinuousLinearMap.comp_apply,← adapt_derivative,
      momentum_derivative,_root_.map_smul]
  rw [he,_root_.map_smul,response_smear,response_smear,Source.times_apply,smul_eq_mul,mul_assoc]

lemma response_heat {q : H4} (hq : q ∈ futureSet) :
    response q (smear Pilot.heat) = (Real.exp (-(q 3)) : ℂ) := by
  rw [response_smear,heat_value ((mom_future q).mpr hq)]
  rfl

lemma response_pulse {q : H4} (hq : q ∈ futureSet) (i : Ix) :
    response q (pulse i) = (Real.exp (-(q 3)) : ℂ) * ↑(KL.lower (mom q) i) := by
  rw [pulse,response_smear,Source.times_apply,heat_value ((mom_future q).mpr hq)]
  rfl

lemma response_adj (q : H4) (f : SpaceTest) :
    response q (Corr.adj f) = conj (response (-q) f) := by
  rw [response_apply,response_apply,← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  simp [Corr.adj,Last.wave,← Complex.exp_conj]
  rfl

end SpinGap.Pilot.Shell
