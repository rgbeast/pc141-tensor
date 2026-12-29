module

public import NormalizationPatch

@[expose] public section

/-! The normalized example has no free parameters apart from its mass.
The labels include the full unreduced rank-two array. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Normalization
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
open Wightman Causal Locality
open ChargeBoundary (Plateau NearZero)
open Reeh (Window response response_apply Inside)
open Dynamics (xyz)
variable {q : Window} {a : ℝ}
attribute [local instance] volumeSpace
variable {u v : Fock.State} {α β : Space3 → ℂ} {f g : SpaceTest} {l : Fock.Momenta}
open Wightman.FieldsOn
open Covariance (labels generators current multiplet)
open Diagonal
variable {D : ℝ} {B : Label} {J : Finset Label}

variable {S U : Set H4} {X : Theory} {b : ℝ} {w : H4}

theorem realization (hm : 0 < m) :
    Conditions (Fock.data m) labels ∧
    Nonempty (Reconstruction.Components (Fock.data m) labels Covariance.ranks) ∧
    Submodule.span ℂ (generators : Set Label) = ⊤ ∧
    Reeh.Normalized (Fock.data m) labels T generators ∧
    (∀ B, ScalarCharge (Fock.data m).W (T 0 0) B) ∧
    (Functionals.components (Locality.conditions hm) (Covariance.multiplet m)).family.EquationOne
      (Functionals.stress (Locality.conditions hm) (Locality.stress hm)).tensor (-1) ∧
    (Fock.data m).Excited ∧ Limits.Edges (Fock.data m) T m (2*m) ∧
    probeSupport (Fock.data m).W shiftTest T = Ici (2*m) ∧
    (∀ S : Set H4, IsOpen S → ((Covariance.system hm).J.projection S = 0 ↔
      Disjoint S (Dynamics.region m))) ∧
    (∀ D : ℝ, 0 < D → ∀ P : Criterion.Probes D,
      Criterion.evaluate ((Fock.data m).W ∘ Criterion.questions P (Fock.data m).A T generators) = 0
      ↔ D ≤ 2*m) :=
  ⟨Locality.conditions hm,⟨Covariance.multiplet _⟩,Covariance.generator_span,
    normalized hm,scalar_charge hm,ward hm,Fock.excited hm,
    Dynamics.edges hm,Dynamics.continuum hm,fun _ => Covariance.spectral hm,
    fun _ hd P => score hm hd P _⟩

end SpinGap.Pilot.Normalization
