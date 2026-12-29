module

public import ShellForms

@[expose] public section

/-! The 012 curl of the two-particle stress vertex. Its squared
amplitude supplies the actual law of the scalar translation coefficient. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Shell
open Profile Last Last.Bochner
open Spectrum Pairing FreeScalar
open Flux (Ix)
open Polarization (mass2 mass2_eq)
variable {m b : ℝ}
open Reconstruction Wightman Wightman.FieldsOn
open Reeh Criterion Reconstruction.Functionals
open Corr (SpaceTest)
variable {L : Type} [AddCommGroup L] [Module ℂ L] {W : Functionals L}
    {R : Labels L} {T : Ix → Ix → L} {p : Words L} {J : Finset L}
    {Tag : Type} {rank : Tag → ℕ}
variable {B : L} {f g : SpaceTest} {i j : Ix}

def amplitude (m : ℝ) (x : Pair) :=
  vertexMode m 1 2 (pulse 0) x - vertexMode m 0 2 (pulse 1) x

lemma amplitude_rapid (m : ℝ) : Rapid (amplitude m) :=
  (mode_rapid m _ _ _).sub (mode_rapid m _ _ _)

lemma amplitude_eq (hm : 0 < m) (x : Pair) :
    amplitude m x =
      ↑(Real.exp (-sumE m x)) * (signal m x : ℂ) * (↑(Real.sqrt 2) : ℂ)⁻¹ := by
  have hc := vertex_signal m x
  simp only [Polarization.curl,Polarization.metric] at hc
  simp at hc
  simp only [amplitude,vertexMode,response_pulse (two_future hm x),lower_two,two_time,← hc]
  ring

def pairMeasure (m : ℝ) := weighted ((shell m).prod (shell m)) (amplitude m)

instance pair_finite (m : ℝ) : IsFiniteMeasure (pairMeasure m) := (amplitude_rapid m).finite _

namespace TensorForm
variable (t : TensorForm W m T) (hr : ∀ i j, W.A (T i j) = T i j)
include t hr

lemma read (a : H4) (i j k l s u : Ix) :
    pairRead W.W shiftTest a (T i j) (T k l) s u =
    gram ((shell m).prod (shell m)) (vertexMode m i j (pulse s))
      (vertexMode m k l (shiftTest a (pulse u))) := by
  rw [← t]
  simp [TensorWightman.QFT.Reconstruction.Functionals.kernel,dagger,hr,pairRead]

theorem probe_law :
    probeCoefficient W.W shiftTest T = charFun ((pairMeasure m).map (two m)) := by
  funext a
  simp only [probeCoefficient,t.read hr]
  rw [← gram_sub (mode_rapid _ _ _ _) (mode_rapid _ _ _ _) (mode_rapid _ _ _ _)
      (mode_rapid _ _ _ _),pairMeasure,weighted_char (amplitude_rapid m).cont (two_cont m)]
  simp only [mode_shift,amplitude,mul_sub]
  rfl

theorem pairs : Pairs W m T := ⟨pairMeasure m,inferInstance,t.probe_law hr⟩

end TensorForm

end SpinGap.Pilot.Shell
