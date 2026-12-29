module

public import NormalizationOperator

@[expose] public section

/-! The class quantified over in the optimality statements. The input
consists of vacuum words and transformations of their labels. -/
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

structure Theory where
  L : Type
  [add : AddCommGroup L]
  [mod : Module ℂ L]
  tag : Type
  rank : tag → ℕ
  W : Functionals L
  R : Labels L
  conditions : Conditions W R
  fields : Reconstruction.Components W R rank
  stress : TensorData W R
  G : Set L
  span : Submodule.span ℂ G = ⊤
  charge : ∀ i ∈ G, ScalarCharge W.W (stress.T 0 0) i

attribute [instance] Theory.add Theory.mod

namespace Theory

def free (hm : 0 < m) : Theory where
  L := Label
  tag := Bool
  rank := Covariance.ranks
  W := Fock.data m
  R := labels
  conditions := Locality.conditions hm
  fields := Covariance.multiplet m
  stress := Locality.stress hm
  G := generators
  span := Covariance.generator_span
  charge := basis_charge hm

def Passes (X : Theory) (D : ℝ) :=
  ScalarThreshold X.W.W shiftTest X.stress.T D

def Silent (X : Theory) (S : Set H4) :=
  ∀ l, SpectralZero (X.W.coefficient l l) S

def support (X : Theory) := {p : H4 | ∀ U, IsOpen U → p ∈ U → ¬ X.Silent U}

lemma free_passes (hm : 0 < m) (hD : 0 < D) : (free hm).Passes D ↔ D ≤ 2*m :=
  Dynamics.threshold hm hD

theorem free_support (hm : 0 < m) : (free hm).support = Dynamics.region m := by
  rw [← Dynamics.joint_support hm]
  change {p : H4 | ∀ U, IsOpen U → p ∈ U →
    ¬ ∀ l, SpectralZero ((Fock.data m).coefficient l l) U} = _
  simp only [not_forall]

end Theory

end SpinGap.Pilot.Normalization
