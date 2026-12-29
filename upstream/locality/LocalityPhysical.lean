module

public import LocalityExchange

@[expose] public section

/-! The full scalar and stress multiplet satisfies the Wightman word
conditions. Its field equations hold with arbitrary spectator words. -/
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

open Covariance (labels current generators charges)

theorem conditions (hm : 0 < m) : Conditions (Fock.data m) labels :=
  (Covariance.conditions_iff hm).mpr (locality hm)

theorem basic (hm : 0 < m) : Cluster.Basic (Fock.data m) labels :=
  ⟨Covariance.covariance hm,locality hm,Dynamics.forward hm⟩

def stress (hm : 0 < m) : TensorData (Fock.data m) labels :=
  (tensor_form m).stress (current m) hm (basic hm)

theorem klein_gordon (hm : 0 < m) (f : SpaceTest) (l r : Words Label) :
    (m : ℂ)^2 * (Fock.data m).W (l ++ (φ,f)::r) +
    (∑ i, (Polarization.sign i : ℂ) *
      (Fock.data m).W (l ++ (φ,partialLast i (partialLast i f))::r)) = 0 :=
  (scalar_form m).klein_gordon (basic hm) f l r

theorem symmetric (hm : 0 < m) (i j : Ix) (f : SpaceTest) (l r : Words Label) :
    (Fock.data m).W (l ++ (T i j,f)::r) = (Fock.data m).W (l ++ (T j i,f)::r) :=
  (tensor_form m).symmetric_words hm (basic hm) i j f l r

theorem conserved (hm : 0 < m) (j : Ix) (f : SpaceTest) (l r : Words Label) :
    ∑ i, (Polarization.sign i : ℂ) * (Fock.data m).W (l ++ (T i j,partialLast i f)::r) = 0 :=
  (tensor_form m).conserved_words (basic hm) j f l r

theorem normalization_iff (hm : 0 < m) {D : ℝ} (P : Criterion.Probes D) :
    Reeh.Normalized (Fock.data m) labels T generators ↔ charges m P :=
  Covariance.charge_iff hm (locality hm) P

end SpinGap.Pilot.Locality
