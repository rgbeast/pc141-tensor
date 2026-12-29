module

public import ShellSurface

@[expose] public section

/-! The scalar and stress one-point functions vanish. A nonzero
mass-shell vector need not have energy weight at its lower endpoint. -/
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

variable (h : Conditions W R)

lemma vacuum_fixed : (physical h).J.projection {0} (physical h).o.Ω = (physical h).o.Ω := by
  let d := physical h
  have hl : Law d.M d.o.Ω (d.J.diagonal d.o.Ω) := d.spectralRepresentation _
  apply fixed_projection _ (measurableSet_singleton _)
  rw [measure_compl (measurableSet_singleton _) (measure_ne_top _ _),hl.atom d.vacuumInvariant,
    tsub_self]

include h in
lemma centered_word (he : (physical h).J.diagonal (ket W p) {0} = 0) : W.W p = 0 := by
  have hv : W.W p = ⟪(physical h).o.Ω,ket W p⟫_ℂ := (W.space.vectors.vacuum_value p).symm
  rw [hv,← vacuum_fixed h,← ContinuousLinearMap.adjoint_inner_right,
    (physical h).J.selfAdjoint _ (measurableSet_singleton _),
    (null_projection (physical h) (measurableSet_singleton _) _).mp he,inner_zero_right]

include h

theorem ScalarForm.centered (s : ScalarForm W m B) (hm : 0 < m) (f : SpaceTest) :
    W.W [(B,f)] = 0 := by
  apply centered_word h
  rw [s.diagonal h,Measure.map_apply (point_cont m).measurable (measurableSet_singleton _)]
  apply measure_mono_null _ (measure_empty : weighted (shell m) (scalar m f) ∅ = 0)
  intro k hk
  have he : energy m k = 0 := congrArg (fun q : H4 => q 3) (show point m k = 0 from hk)
  exact ((hm.trans_le (energy_floor m k)).ne' he).elim

theorem TensorForm.centered (t : TensorForm W m T) (hm : 0 < m) (i j : Ix) (g : SpaceTest) :
    W.W [(T i j,g)] = 0 := by
  apply centered_word h
  rw [t.diagonal h,Measure.map_apply (two_cont m).measurable (measurableSet_singleton _)]
  apply measure_mono_null _ (measure_empty :
    weighted ((shell m).prod (shell m)) (vertexMode m i j g) ∅ = 0)
  intro x hx
  have he : sumE m x = 0 := congrArg (fun q : H4 => q 3) (show two m x = 0 from hx)
  exact (((mul_pos two_pos hm).trans_le
    ((invariant_floor m x).trans (below_energy m x))).ne' he).elim

omit h in
lemma energy_eq_mass {k : Space3} (he : energy m k = m) : k = 0 := by
  have hs := energy_sq m k
  rw [he] at hs
  simp only [Spectrum.sq,dot] at hs
  have ha : k.1 = 0 := by nlinarith [_root_.sq_nonneg k.2.1,_root_.sq_nonneg k.2.2]
  have hb : k.2.1 = 0 := by nlinarith [_root_.sq_nonneg k.1,_root_.sq_nonneg k.2.2]
  have hc : k.2.2 = 0 := by nlinarith [_root_.sq_nonneg k.1,_root_.sq_nonneg k.2.1]
  exact Prod.ext ha (Prod.ext hb hc)

theorem ScalarForm.no_rest_atom (s : ScalarForm W m B) (f : SpaceTest) :
    (physical h).J.projection {q | q 3 = m} (ket W [(B,f)]) = 0 := by
  have hs : MeasurableSet {q : H4 | q 3 = m} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  rw [← null_projection _ hs,s.diagonal h,Measure.map_apply (point_cont m).measurable hs]
  apply (withDensity_absolutelyContinuous _ _)
  apply (withDensity_absolutelyContinuous _ _)
  apply measure_mono_null _ (measure_singleton (μ := dx) 0)
  intro k hk
  exact energy_eq_mass (m := m) hk

end SpinGap.Pilot.Shell
