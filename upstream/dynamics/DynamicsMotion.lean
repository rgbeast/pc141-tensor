module

public import DynamicsCluster

@[expose] public section

/-! Identification of the joint projection-valued measure on each
open set once the frame action is available. Locality is unnecessary. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Dynamics
open Profile Last Last.Bochner
open Shell Fock Reconstruction
open Corr (SpaceTest)
open Flux (Ix)
variable {n : ℕ} {u v : Fock.State} {A B : Fock.Kernel} {m : ℝ}
    {f g : SpaceTest} {c : Label} {l r : Words Label}

variable {R : Labels Label} {S : Set H4}
abbrev V (m : ℝ) := (Fock.data m).space.vectors

theorem clusters (hm : 0 < m) (h : (Fock.data m).Covariant R) :
    Clusters ((V m).motion h) (V m).vacuum (V m).ket := by
  obtain ⟨x,hx⟩ := sequence hm
  refine ⟨x,fun l r => ?_⟩
  have hl : ⟪(V m).ket l,(V m).vacuum.Ω⟫_ℂ = conj ((Fock.data m).W l) :=
    ((V m).gram l []).trans (by simp [TensorWightman.QFT.Reconstruction.Functionals.kernel,Functionals.adjoint])
  have hr : ⟪(V m).vacuum.Ω,(V m).ket r⟫_ℂ = (Fock.data m).W r := (V m).gram [] r
  rw [hl,hr]
  simpa only [TensorWightman.QFT.Reconstruction.Cyclic.translate,
    TensorWightman.QFT.Reconstruction.Cyclic.gram] using!
    (show Tendsto (fun n => (Fock.data m).kernel l (shiftWord (x n) r)) atTop
      (𝓝 (conj ((Fock.data m).W l) * (Fock.data m).W r)) from hx l r)

theorem vacuum_tests (hm : 0 < m) (h : (Fock.data m).Covariant R) :
    VacuumTests ((V m).motion h) (V m).vacuum (V m).ket where
  total := (V m).total
  fixes x := (V m).fixes h (Frame.move x)
  continuous l := by
    rw [(V m).coefficient]
    exact ((Fock.data m).continuous_coefficient _ _).continuousAt
  forward l := by
    rw [(V m).coefficient]
    exact forward hm l
  cluster := clusters hm h

theorem projection (hm : 0 < m) (h : (Fock.data m).Covariant R) (hs : IsOpen S) :
    (vacuum_tests hm h).data.J.projection S = 0 ↔ Disjoint S (region m) := by
  change (vacuum_tests hm h).scalar.P S = 0 ↔ _
  rw [(vacuum_tests hm h).excluded hs,← joint hm hs]
  exact forall_congr' fun l => by rw [(V m).coefficient]

theorem six_projection (hm : 0 < m) (h : (Fock.data m).Covariant R) (hs : IsOpen S) :
    (vacuum_tests hm h).data.J.projection S = 0 ↔ Six m S := by
  rw [projection hm h hs,six_iff hm hs,joint hm hs]

end SpinGap.Pilot.Dynamics
