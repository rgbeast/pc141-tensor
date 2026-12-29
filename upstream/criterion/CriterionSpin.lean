module

public import CriterionPair

@[expose] public section

/-! One positive four-term reading tests the entire open spin window.
Symmetry, conservation and charge normalization play no role in this identity. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Criterion
open Profile Last Last.Bochner
open Corr (SpaceTest)
open Reeh
variable {f g : SpaceTest} {S : Set H4} {p : H4}
open Cluster
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {u v : E} {μ : Measure H4}
open Reconstruction Wightman Wightman.FieldsOn
open Flux (Ix)
variable {L : Type} [AddCommGroup L] [Module ℂ L] {W : Functionals L}
    {R : Labels L} {V : Cyclic W.kernel E} {T : Ix → Ix → L}
    {B C : L} {i j : Ix} {D : ℝ}

variable (h : W.Covariant R) (ht : ∀ i j, W.A (T i j) = T i j)
include h ht

theorem spin_real (hg : Mask S g) :
    spinValue W T g = ↑(spinValue W T g).re := by
  let Y := W.space.vectors
  rw [spin_reading Y h ht,spin_integral h ht,as_pair Y h ht]
  exact hg.reading_real (orbit_regular Y h _).bochner

theorem spin_nonneg (hg : Mask S g) : 0 ≤ (spinValue W T g).re := by
  let Y := W.space.vectors
  rw [spin_reading Y h ht]
  exact hg.nonnegative (orbit_regular Y h _)

theorem spin_zero (hg : Mask S g) :
    (spinValue W T g).re = 0 ↔ SpectralZero (probeCoefficient W.W shiftTest T) S := by
  let Y := W.space.vectors
  rw [spin_reading Y h ht,as_pair Y h ht]
  exact hg.detects (orbit_regular Y h _)

theorem spin_positive (hg : Mask S g) :
    0 < (spinValue W T g).re ↔ ¬SpectralZero (probeCoefficient W.W shiftTest T) S := by
  rw [← spin_zero h ht hg]
  exact (spin_nonneg h ht hg).lt_iff_ne.trans ne_comm

theorem threshold (hg : Mask (spinWindow D) g) :
    (spinValue W T g).re = 0 ↔ ScalarThreshold W.W shiftTest T D :=
  spin_zero h ht hg

theorem threshold_complex (hg : Mask (spinWindow D) g) :
    spinValue W T g = 0 ↔ ScalarThreshold W.W shiftTest T D := by
  rw [spin_real h ht hg,Complex.ofReal_eq_zero,threshold h ht hg]

end SpinGap.Pilot.Criterion
