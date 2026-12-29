module

public import NormalizationAttained

@[expose] public section

/-! The set of uniform energy bounds at a fixed input and the greatest
comparison coefficient over all positive thresholds. -/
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

open SpinGap.Pilot.Normalization.Theory

theorem energy_bounds (hD : 0 < D) :
    {b : ℝ | ∀ X : Theory, X.Passes D → b ∈ Limits.cuts X.W} = Iic (D/2) := by
  ext b
  constructor
  · intro h
    have h' : b ∈ Limits.cuts (Fock.data (D/2)) :=
      h (free (half_pos hD)) ((free_passes _ hD).mpr (by linarith))
    rwa [Dynamics.cutoff (half_pos hD)] at h'
  intro h X ht l g hg hs
  have hb : b ≤ D/2 := h
  exact (Functionals.theorem_one X.conditions X.fields X.stress X.span X.charge hD ht l l).2
    g hg (fun p hp => ⟨(hs hp).1,(hs hp).2.trans_le hb⟩)

theorem optimal :
    IsGreatest {r : ℝ | ∀ (D : ℝ), 0 < D → ∀ X : Theory, X.Passes D →
      r*D ∈ Limits.cuts X.W} (1/2) := by
  constructor
  · intro D hD
    exact (show 1/2*D ∈ {b : ℝ | ∀ X : Theory, X.Passes D → b ∈ Limits.cuts X.W}
      by rw [energy_bounds hD,mem_Iic]; linarith)
  intro r hr
  have h : r*1 ∈ {b : ℝ | ∀ X : Theory, X.Passes 1 → b ∈ Limits.cuts X.W} :=
    hr 1 one_pos
  rw [energy_bounds one_pos,mem_Iic,mul_one] at h
  exact h

theorem exact_scale (hD : 0 < D) :
    ∃ X : Theory, X.W.Excited ∧ Limits.Edges X.W X.stress.T (D/2) D ∧
      X.support = Dynamics.region (D/2) := by
  have hm := half_pos hD
  have h := Dynamics.edges hm
  rw [mul_div_cancel₀ D two_ne_zero] at h
  exact ⟨free hm,Fock.excited hm,h,free_support hm⟩

end SpinGap.Pilot.Normalization
