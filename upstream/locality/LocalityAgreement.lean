module

public import LocalityPatch

@[expose] public section

/-! Equality for local normally ordered scalar products implies
equality for an arbitrary stress insertion in the spacelike complement. -/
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
open Reeh (response response_apply response_bound response_continuous response_shift)
variable {B C : Pair → ℂ}
variable {c : Bool × Bool} {w y : Fock.State} {P Q : (Bool × Bool) → Pair → ℂ}
open ChargeBoundary (center center_small center_compact localBump)
variable {a b : Option Ix}

def ProductsAgree (m : ℝ) (g : SpaceTest) (u v w y : Fock.State) :=
  ∀ a b : SpaceTest, HasCompactSupport ⇑a → HasCompactSupport ⇑b → Separate a g → Separate b g →
    bracket m u (normal m a b v) = bracket m w (normal m a b y)

theorem point_agrees (d : Domain u v w y) (h : ProductsAgree m g u v w y)
    (hg : HasCompactSupport ⇑g) (hx : Apart x g) (a b : Option Ix) :
    Valid m u v w y (phase m x (product m a b)) := by
  refine ⟨phase_bounded m x (product_bounded _ _ _),?_⟩
  have ht := normal_limit m a b x d.left d.right
  have hs := normal_limit m a b x d.left' d.right'
  refine tendsto_nhds_unique (ht.congr' ?_) hs
  filter_upwards [spike_apart hg hx] with n hn
  exact h _ _ (spike_compact _ _ _) (spike_compact _ _ _) (hn a) (hn b)

theorem vertex_agrees (d : Domain u v w y) (h : ProductsAgree m g u v w y)
    (hg : HasCompactSupport ⇑g) (hx : Apart x g) (i j : Ix) :
    Agrees m u v w y (phase m x (vertex m i j)) := by
  rw [← canonical_phase]
  exact (canonical_valid d (point_agrees d h hg hx) i j).2

theorem stress_agrees (d : Domain u v w y) (h : ProductsAgree m g u v w y)
    (hg : HasCompactSupport ⇑g) (hs : Separate f g) (i j : Ix) :
    bracket m u (tensor m i j f v) = bracket m w (tensor m i j f y) := by
  rw [tensor_symbol _ _ _ _ d.left d.right,tensor_symbol _ _ _ _ d.left' d.right',
    evaluate_smear m f d.left d.right (vertex_bounded _ _ _),
    evaluate_smear m f d.left' d.right' (vertex_bounded _ _ _)]
  apply congrArg ((2:ℂ)⁻¹ * ·)
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ tsupport f
  · exact congrArg (f x * ·) (show evaluate m u v _ = evaluate m w y _ from
      vertex_agrees d h hg (hs x hx) i j)
  simp only [image_eq_zero_of_notMem_tsupport hx,zero_mul]

end SpinGap.Pilot.Locality
