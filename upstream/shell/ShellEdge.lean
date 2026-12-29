module

public import ShellLaw

@[expose] public section

/-! One shell sector fixes an upper bound on the gap. The pair law
and the universal inequality force equality at both edges. -/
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

namespace Particle
variable (e : Particle W m p) (hm : 0 < m) (c : Conditions W R)
include e hm

theorem variance (h : W.Covariant R) :
    W.W (dagger W.A p ++ p) ≠ conj (W.W p) * W.W p := by
  obtain ⟨μ,hμ,hr,he⟩ := e
  let V := W.space.vectors
  rw [← V.coefficient h] at he
  have hl : Law (V.motion h) (V.ket p) (μ.map (point m)) := congrFun he.symm
  intro hzero
  have hx := (V.projection_iff p).mpr hzero
  change V.ket p - V.vacuum.P (V.ket p) = 0 at hx
  rw [V.vacuum.project,V.vacuum_value] at hx
  have hi (x : H4) : (V.motion h).shift x (V.ket p) = V.ket p := by
    change V.action h (Frame.move x) _ = _
    rw [sub_eq_zero.mp hx,_root_.map_smul,V.fixes]
  have hz := hl.atom hi
  have ha : (μ.map (point m)) {0} = 0 := by
    rw [Measure.map_apply (point_cont m).measurable (measurableSet_singleton _)]
    apply measure_mono_null _ (measure_empty : μ ∅ = 0)
    intro k hk
    have he' : energy m k = 0 := congrArg (fun q : H4 => q 3) (show point m k = 0 from hk)
    exact ((hm.trans_le (energy_floor m k)).ne' he').elim
  rw [ha,Measure.map_apply (point_cont m).measurable MeasurableSet.univ,
    preimage_univ] at hz
  exact hr _ isOpen_univ (mem_univ _) hz.symm

theorem excited (h : W.Covariant R) : W.Excited := ⟨p,e.variance hm h⟩

theorem pin (h : W.Covariant R) (z : Pairs W m T) (hr : ∀ i j, W.A (T i j) = T i j)
    {a d : ℝ} (q : Limits.Edges W T a d) : a = m ∧ d = 2*m := by
  have ha : a ∈ Limits.cuts W := by rw [q.energy]; exact mem_Iic.mpr le_rfl
  have hu := (e.cut h hm a).mp (ha p)
  have hl := (q.spin _ (mul_pos two_pos hm)).mp (z.threshold h hm hr)
  constructor <;> linarith [q.upper]

include c in
theorem exact_edges (C : Reconstruction.Components W R rank)
    (hg : Submodule.span ℂ (J : Set L) = ⊤) (ht : Normalized W R T J) (z : Pairs W m T) :
    Limits.Edges W T m (2*m) := by
  obtain ⟨a,d,q⟩ := Limits.edges_of c C hg ht (e.excited hm c.covariant)
  obtain ⟨K,rfl,_⟩ := ht
  obtain ⟨rfl,rfl⟩ := e.pin hm c.covariant z K.real q
  exact q

end Particle

end SpinGap.Pilot.Shell
