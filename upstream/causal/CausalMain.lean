module

public import CausalFields

@[expose] public section

/-! Causality of the scalar subfield inside the joint scalar and stress
word system. Both spectator words can include arbitrary tensor components. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Causal
open Profile Last Last.Bochner
open Shell Fock Reconstruction
open Corr (SpaceTest)
open Flux (Ix)
open Complex (I)
open Pairing (dot)
open FreeScalar (energy)
open Covariance (four)
variable {m s t r a b : ℝ} {d : Axis} {k : Space3} {z : ℂ} {x : H4}
open Wightman
variable {u v : Fock.State} {α β : Space3 → ℂ} {f g : SpaceTest} {l : Fock.Momenta}

theorem microcausality (hm : 0 < m) :
    (∀ h : SpaceTest, HasCompactSupport ⇑h → (∀ x ∈ tsupport h, square x < 0) →
      (∫ k, scalar m h k ∂σ m) = ∫ k, negative m h k ∂σ m) ∧
    ∀ f g : SpaceTest, HasCompactSupport ⇑f → HasCompactSupport ⇑g → Separate f g →
      contraction m f g = contraction m g f ∧
      (∀ v : Fock.State, Good v → field m f (field m g v) = field m g (field m f v)) ∧
      ∀ l r : Words Label, (Fock.data m).W (l ++ (φ,f) :: (φ,g) :: r) =
        (Fock.data m).W (l ++ (φ,g) :: (φ,f) :: r) :=
  ⟨fun _ => pauli_jordan hm,fun _ _ hf hg hs =>
    ⟨crossing_symmetry hm hf hg hs,fun _ => field_local hm hf hg hs,scalar_local hm hf hg hs⟩⟩

end SpinGap.Pilot.Causal
