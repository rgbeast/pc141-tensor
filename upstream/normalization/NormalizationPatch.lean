module

public import NormalizationLocal

@[expose] public section

/-! For connected probes the same result removes the vacuum point.
One patch and any tail of its fixed sample family suffice. -/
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

theorem Theory.patch_iff (X : Theory) (hs : IsOpen S) (hu : IsOpen U) (hne : U.Nonempty)
    (N : ℕ) :
    (∀ p ∈ Reeh.selected X.G U N, SpectralZero (Limits.connected X.W p) S) ↔
      X.Silent (S \ {0}) := by
  let V := X.W.space.vectors
  let s := Reeh.system V X.conditions
  rw [Limits.patch_connected s hs hu hne X.span N]
  exact ⟨Limits.restore s hs,Limits.subtract s hs (V.state_unique X.conditions)⟩

theorem universal_patch (hD : 0 < D) (hs : IsOpen S) (hu : IsOpen U) (hne : U.Nonempty)
    (N : ℕ) :
    (∀ X : Theory, X.Passes D → ∀ p ∈ Reeh.selected X.G U N,
        SpectralZero (Limits.connected X.W p) S) ↔
      Disjoint S {p : H4 | 0 ≤ p 3 ∧ (D/2)^2 ≤ Last.square p} := by
  simp_rw [Theory.patch_iff _ hs hu hne N]
  rw [universal_words hD (hs.sdiff isClosed_singleton),Set.disjoint_left,Set.disjoint_left]
  constructor
  · intro h p hp he
    refine h ⟨hp,?_⟩ (Or.inr he)
    intro h₀
    have hsq : Last.square p = 0 := by
      rw [show p = 0 from h₀]
      simp [Last.square,Last.spatial]
    exact (pow_pos (half_pos hD) 2).not_ge (he.2.trans_eq hsq)
  rintro h p hp (rfl|he)
  · exact hp.2 rfl
  · exact h hp.1 he

end SpinGap.Pilot.Normalization
