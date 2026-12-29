module

public import ShellJoint

@[expose] public section

/-! Spectral separation of the scalar and tensor vectors. Neither a
mixed two-point function nor a centering hypothesis is required. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Shell
open TensorWightman.QFT.Wightman.FieldsOn (null_projection)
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

def surface (m : ℝ) := {q : H4 | Last.square q = m^2}

lemma surface_meas (m : ℝ) : MeasurableSet (surface m) :=
  (isClosed_eq square_continuous continuous_const).measurableSet

lemma fixed_projection {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (J : Last.Joint E) {S : Set H4} (hs : MeasurableSet S) (u : E)
    (he : J.diagonal u Sᶜ = 0) : J.projection S u = u := by
  have hi := measure_add_measure_compl (μ := J.diagonal u) hs
  rw [he,add_zero] at hi
  have ha := J.diagonalIdentity S hs u
  rw [hi,J.diagonalIdentity univ MeasurableSet.univ,J.univ,ContinuousLinearMap.id_apply] at ha
  symm
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_left,← ContinuousLinearMap.adjoint_inner_right,J.selfAdjoint S hs,map_sub,
    ← ContinuousLinearMap.comp_apply,J.intersection S S hs hs,inter_self,sub_self,
    inner_zero_right,sub_zero,inner_sub_right,ha,sub_self]

variable (h : Conditions W R)

theorem ScalarForm.on_surface (s : ScalarForm W m B) (f : SpaceTest) :
    (physical h).J.projection (surface m) (ket W [(B,f)]) = ket W [(B,f)] := by
  apply fixed_projection _ (surface_meas m)
  rw [s.diagonal h,Measure.map_apply (point_cont m).measurable (surface_meas m).compl]
  apply measure_mono_null _ (measure_empty : weighted (shell m) (scalar m f) ∅ = 0)
  intro k hk
  exact (hk (square_point m k)).elim

theorem TensorForm.off_surface (t : TensorForm W m T) (hm : 0 < m) (i j : Ix) (g : SpaceTest) :
    (physical h).J.projection (surface m) (ket W [(T i j,g)]) = 0 := by
  rw [← null_projection _ (surface_meas m),t.diagonal h,
    Measure.map_apply (two_cont m).measurable (surface_meas m)]
  apply measure_mono_null _ (measure_empty :
    weighted ((shell m).prod (shell m)) (vertexMode m i j g) ∅ = 0)
  intro x hx
  have he : Last.square (two m x) = m^2 := hx
  exfalso
  nlinarith [pair_floor hm x]

include h in
theorem mixed_zero (s : ScalarForm W m B) (t : TensorForm W m T) (hm : 0 < m)
    (i j : Ix) (f g : SpaceTest) : W.kernel [(B,f)] [(T i j,g)] = 0 := by
  have he : W.kernel [(B,f)] [(T i j,g)] = ⟪ket W [(B,f)],ket W [(T i j,g)]⟫_ℂ :=
    (W.space.vectors.gram _ _).symm
  rw [he,← s.on_surface h,← ContinuousLinearMap.adjoint_inner_right,
    (physical h).J.selfAdjoint _ (surface_meas m),t.off_surface h hm,inner_zero_right]

end SpinGap.Pilot.Shell
