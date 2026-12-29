module

public import ShellSpin
public import ShellKlein

@[expose] public section

/-! The abstract spectral laws agree as measures with the diagonal
laws in the reconstructed Hilbert space. -/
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

variable (h : Conditions W R)
def ket (W : Functionals L) (p : Words L) : W.Hilbert := W.space.vectors.ket p

lemma diagonal_eq {ρ : Measure H4} [IsFiniteMeasure ρ] (he : W.coefficient p p = charFun ρ) :
    (physical h).J.diagonal (ket W p) = ρ := by
  rw [← W.space.vectors.coefficient_eq h] at he
  exact wave_unique fun x => ((physical h).spectralRepresentation (ket W p) x).trans (congrFun he x)

theorem ScalarForm.diagonal (s : ScalarForm W m B) (f : SpaceTest) :
    (physical h).J.diagonal (ket W [(B,f)]) = (weighted (shell m) (scalar m f)).map (point m) := by
  have := (scalar_rapid m f).finite (shell m)
  apply diagonal_eq
  funext a
  change W.kernel [(B,f)] [(B,shiftTest a f)] = _
  rw [s,weighted_char (scalar_rapid m f).cont (point_cont m)]
  exact congrArg (gram (shell m) (scalar m f)) (funext (scalar_shift _ _ _))

theorem TensorForm.diagonal (t : TensorForm W m T) (i j : Ix) (f : SpaceTest) :
    (physical h).J.diagonal (ket W [(T i j,f)]) =
      (weighted ((shell m).prod (shell m)) (vertexMode m i j f)).map (two m) := by
  have := (mode_rapid m i j f).finite ((shell m).prod (shell m))
  apply diagonal_eq
  funext a
  change W.kernel [(T i j,f)] [(T i j,shiftTest a f)] = _
  rw [t,weighted_char (mode_rapid m i j f).cont (two_cont m)]
  exact congrArg (gram _ (vertexMode m i j f)) (funext (mode_shift _ _ _ _ _))

theorem TensorForm.probe_diagonal (A : TensorData W R) (t : TensorForm W m A.T) :
    (physical h).J.diagonal (Functionals.stress h A).probe = (pairMeasure m).map (two m) := by
  have he := (Functionals.stress h A).probe_coefficient
  have hr : (observables h).translated = shiftTest := W.space.vectors.translations h
  rw [recovers,hr] at he
  have hp := t.probe_law A.real
  apply wave_unique
  intro x
  refine ((physical h).spectralRepresentation (Functionals.stress h A).probe x).trans ?_
  exact congrFun (he.symm.trans hp) x

theorem TensorForm.probe_mass (A : TensorData W R) (t : TensorForm W m A.T) :
    (Functionals.stress h A).massLaw = (pairMeasure m).map (restMass m) := by
  rw [CompactStress.massLaw,t.probe_diagonal h A,
    Measure.map_map measurable_mass (two_cont m).measurable]
  exact congrArg (fun f => (pairMeasure m).map f) (funext (mass_two m))

end SpinGap.Pilot.Shell
