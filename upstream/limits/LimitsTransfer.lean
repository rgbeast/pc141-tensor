module

public import LimitsEndpoint

@[expose] public section

/-! A positive cut attained along arbitrarily late approximants suffices
for the full limit. Vacuum simplicity is recovered using the derived mass gap. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Limits
open Profile Last Last.Bochner
open Reconstruction Wightman
open Corr (SpaceTest)
variable {L : Type} [AddCommGroup L] [Module ℂ L]
    {R : Labels L} {W : Functionals L} {X : ℕ → Functionals L}
    {A : L →ₛₗ[starRingEnd ℂ] L} {w : Words L → ℂ}
open Criterion Cluster
variable {S : Set H4} {f g : SpaceTest} {p q : Words L}
open Reeh Wightman.FieldsOn
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {V : Cyclic W.kernel E} {D : ℝ} {G : Set L} {U : Set H4} {N : ℕ}
open Diagonal Reconstruction.Functionals
open Flux (Ix)
variable {Tag : Type} {rank : Tag → ℕ} {J : Finset L} {T : Ix → Ix → L}
    {P : Probes D}

theorem Certified.gap (h : Certified W R T J D)
    (C : Reconstruction.Components W R rank)
    (hg : Submodule.span ℂ (J : Set L) = ⊤) (hD : 0 < D) (p q : Words L) :
    SpectralZero (W.coefficient p q) (lowMass (D/2)) ∧
      SpectralZero (W.coefficient p q) (energyWindow (D/2)) := by
  obtain ⟨K,he,hc⟩ := h.2.1
  have ht := h.2.2
  rw [← he] at ht hc
  exact Functionals.theorem_one h.1 C K hg hc hD ht p q

namespace Approaches
variable (h : Approaches X A w) (hs : ∀ n, Stationary (X n))
    (K : Kinematics A R rank) (hg : Submodule.span ℂ (J : Set L) = ⊤)
    (hD : 0 < D)
include hs hg hD

theorem frequent_conditions
    (he : ∃ᶠ n in atTop, Certified (X n) R K.T J D) :
    Conditions h.limit R := by
  apply (h.isolated hs (opens (D/2)) (contains (half_pos hD)) (R := R) ?_).1
  apply he.mono
  intro n c
  refine ⟨c.1,fun p => ?_⟩
  rw [low_eq]
  exact (c.gap (K.components (h.adjoint n)) hg hD p p).1

theorem frequent
    (he : ∃ᶠ n in atTop, Certified (X n) R K.T J D) :
    Certified h.limit R K.T J D := by
  let P := standard D
  apply (certified_iff K rfl P).mpr
  refine ⟨h.frequent_conditions hs K hg hD he,?_⟩
  exact tendsto_nhds_unique_of_frequently_eq (h.scores K.T J P) tendsto_const_nhds
    (he.mono fun n c => ((certified_iff K (h.adjoint n) P).mp c).2)

theorem transfer
    (he : ∀ b : ℝ, 0 < b → b < D → ∃ᶠ n in atTop, Certified (X n) R K.T J b) :
    Certified h.limit R K.T J D := by
  have hc (b : ℝ) (hb : 0 < b) (hl : b < D) :=
    h.frequent hs K hg hb (he b hb hl)
  have ht := hc _ (half_pos hD) (half_lt_self hD)
  exact ⟨ht.1,ht.2.1,endpoint hD (fun b hb hl => (hc b hb hl).2.2)⟩

theorem variable_threshold {d : ℕ → ℝ}
    (he : ∀ n, Certified (X n) R K.T J (d n))
    (hd : ∀ b : ℝ, b < D → ∃ᶠ n in atTop, b < d n) :
    Certified h.limit R K.T J D :=
  h.transfer hs K hg hD
    (fun b hb hl => (hd b hl).mono fun n hn => (he n).lower hb hn.le)

end Approaches

end SpinGap.Pilot.Limits
