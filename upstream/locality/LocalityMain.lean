module

public import LocalityPhysical

@[expose] public section

/-! A local Wightman realization at every strictly positive mass.
The stress normalization is isolated from the construction. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Locality
open Profile Last Last.Bochner
open Shell Fock Reconstruction
open Corr (SpaceTest)
open Flux (Ix)
open Complex (I)
open Pairing (dot)
open FreeScalar (energy)
open FreeScalar (Pair)
variable {K : Pair → ℂ} {A : Fock.Kernel}
variable {m : ℝ} {i j : Ix} {k p : Space3} {x : H4} {n : ℕ}
open Wightman Causal
variable {u v : Fock.State} {α β : Space3 → ℂ} {f g : SpaceTest} {l : Fock.Momenta}
variable {c d : Channel}

open Covariance (labels generators charges ranks)
open Wightman.FieldsOn

theorem realization (hm : 0 < m) :
    Conditions (Fock.data m) labels ∧
    Nonempty (Reconstruction.Components (Fock.data m) labels ranks) ∧
    (∃ A : TensorData (Fock.data m) labels, A.T = T) ∧
    (Fock.data m).Excited ∧
    Limits.Edges (Fock.data m) T m (2*m) ∧
    probeSupport (Fock.data m).W shiftTest T = Ici (2*m) ∧
    (∀ S : Set H4, IsOpen S → ((Covariance.system hm).J.projection S = 0 ↔
      Disjoint S (Dynamics.region m))) ∧
    (∀ {D : ℝ} (P : Criterion.Probes D), Reeh.Normalized (Fock.data m) labels T generators ↔
      charges m P) :=
  ⟨conditions hm,⟨Covariance.multiplet _⟩,⟨stress hm,rfl⟩,Fock.excited hm,
    Dynamics.edges hm,Dynamics.continuum hm,fun _ => Covariance.spectral hm,normalization_iff hm⟩

end SpinGap.Pilot.Locality
