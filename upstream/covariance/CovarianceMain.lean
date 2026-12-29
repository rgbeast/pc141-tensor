module

public import CovarianceCharge

@[expose] public section

/-! The massive scalar and its tensor square carry the full frame
action. Locality is the only remaining clause of Conditions. -/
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

open Wightman.FieldsOn
theorem realization (hm : 0 < m) :
    (Fock.data m).Covariant labels ∧
    Nonempty (Reconstruction.Components (Fock.data m) labels ranks) ∧
    (∃ A : Reeh.Current (Fock.data m) labels, A.T = T) ∧
    (∀ S : Set H4, IsOpen S →
      ((system hm).J.projection S = 0 ↔ Disjoint S (Dynamics.region m))) ∧
    (∀ S : Set H4, IsOpen S → S.Nonempty → ∀ N,
      Last.Total (fun p : Reeh.selected (range basis) S N => (Dynamics.V m).ket p.1)) ∧
    (Conditions (Fock.data m) labels ↔ (Fock.data m).Local) ∧
    Limits.Edges (Fock.data m) T m (2*m) ∧
    probeSupport (Fock.data m).W shiftTest T = Ici (2*m) :=
  ⟨covariance hm,⟨multiplet m⟩,⟨current m,rfl⟩,fun _ => spectral hm,fun _ => sampled hm,
    conditions_iff hm,Dynamics.edges hm,Dynamics.continuum hm⟩

end SpinGap.Pilot.Covariance
