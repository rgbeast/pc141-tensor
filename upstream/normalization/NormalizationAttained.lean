module

public import NormalizationAllowed

@[expose] public section

/-! Sharpness point by point. The model may depend on the momentum but
is fixed for all neighborhoods of this momentum. -/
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

theorem on_shell (hD : 0 < D) (hw : w ∈ allowed D) :
    ∃ m : ℝ, ∃ hm : 0 < m, (free hm).Passes D ∧
      (w = 0 ∨ (0 ≤ w 3 ∧ Last.square w = m^2)) := by
  rcases hw with h|⟨ht,h⟩
  · exact ⟨D/2,half_pos hD,(free_passes _ hD).mpr (by linarith),Or.inl h⟩
  have hp : 0 < Last.square w := lt_of_lt_of_le (pow_pos (half_pos hD) 2) h
  have he := Real.sq_sqrt hp.le
  have hm := Real.sqrt_pos.mpr hp
  have hb : D/2 ≤ Real.sqrt (Last.square w) := by nlinarith
  exact ⟨_,hm,(free_passes hm hD).mpr (by linarith),Or.inr ⟨ht,he.symm⟩⟩

theorem attained (hD : 0 < D) (hw : w ∈ allowed D) :
    ∃ m : ℝ, ∃ hm : 0 < m, (free hm).Passes D ∧ w ∈ (free hm).support := by
  obtain ⟨m,hm,hd,hs⟩ := on_shell hD hw
  refine ⟨m,hm,hd,?_⟩
  rw [free_support]
  exact hs.imp_right fun h => ⟨h.1,Or.inl h.2⟩

theorem support_union (hD : 0 < D) :
    (⋃ X : Theory, ⋃ (_ : X.Passes D), X.support) = allowed D := by
  apply le_antisymm
  · exact iUnion_subset fun _ => iUnion_subset fun ht => Theory.bound hD ht
  intro p hp
  obtain ⟨m,hm,ht,hs⟩ := attained hD hp
  exact mem_iUnion.mpr ⟨free hm,mem_iUnion.mpr ⟨ht,hs⟩⟩

theorem universal (hD : 0 < D) (hs : IsOpen S) :
    (∀ X : Theory, X.Passes D → X.system.J.projection S = 0) ↔
    Disjoint S (allowed D) := by
  refine ⟨fun hz => Set.disjoint_left.mpr ?_,fun hd _ ht => Theory.projection hD ht hs hd⟩
  intro p hp h
  obtain ⟨m,hm,ht,hp'⟩ := attained hD h
  exact hp' S hs hp (((free hm).silent_iff hs).mpr (hz _ ht))

theorem universal_words (hD : 0 < D) (hs : IsOpen S) :
    (∀ X : Theory, X.Passes D → X.Silent S) ↔ Disjoint S (allowed D) := by
  simp_rw [Theory.silent_iff _ hs]
  exact universal hD hs

end SpinGap.Pilot.Normalization
