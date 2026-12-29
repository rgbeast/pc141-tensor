module

public import NormalizationCharge

@[expose] public section

/-! Local normalization for arbitrary linear combinations of components.
The charge identity holds with both spectator words and complex tests. -/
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

theorem normalized (hm : 0 < m) : Reeh.Normalized (Fock.data m) labels T generators :=
  (Locality.normalization_iff hm (Criterion.standard 1)).mpr (charges hm _)

lemma basis_charge (hm : 0 < m) :
    ∀ B ∈ (generators : Set Label), ScalarCharge (Fock.data m).W (T 0 0) B := by
  obtain ⟨_,_,h⟩ := normalized hm
  exact h

theorem commutator (hm : 0 < m) (B : Label) :
    (Functionals.stress (Locality.conditions hm) (Locality.stress hm)).Commutator B := by
  apply scalar_generators Covariance.generator_span _ B
  rw [Functionals.recovers]
  exact basis_charge hm

theorem scalar_charge (hm : 0 < m) (B : Label) : ScalarCharge (Fock.data m).W (T 0 0) B := by
  have h := scalar_charge_iff.mpr (commutator hm B)
  rw [Functionals.recovers] at h
  exact h

theorem normalized_any (hm : 0 < m) (J : Finset Label) :
    Reeh.Normalized (Fock.data m) labels T J :=
  ⟨Locality.stress hm,rfl,fun B _ => scalar_charge hm B⟩

theorem translation_law (hm : 0 < m) (ha : 0 < a) (hq : Window.Fits a q)
    (hf : Inside (NearZero a) f) (B : Label) (l r : Words Label) :
    I * ((Fock.data m).W (l ++ (T 0 0,q.test)::(B,f)::r) -
      (Fock.data m).W (l ++ (B,f)::(T 0 0,q.test)::r)) =
      (Fock.data m).W (l ++ (B,-partialLast 0 f)::r) := by
  have h := Reeh.fixed_action (Locality.conditions hm) (Locality.stress hm) ha hq B
    (scalar_charge hm B) hf
  exact (Reeh.charge_test (Reeh.system (Dynamics.V m) (Locality.conditions hm))
    q.test_support hf.1).mp ((Reeh.check_iff (Dynamics.V m)).mpr h) l r

theorem ward (hm : 0 < m) :
    (Functionals.components (Locality.conditions hm) (Covariance.multiplet m)).family.EquationOne
      (Functionals.stress (Locality.conditions hm) (Locality.stress hm)).tensor (-1) :=
  Functionals.ward _ _ _ Covariance.generator_span (basis_charge hm)

end SpinGap.Pilot.Normalization
