module

public import CriterionSpin

@[expose] public section

/-! One real number for symmetry, conservation, translation normalization
and the chosen threshold. The three smears do not depend on a field theory. -/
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
open ChargeBoundary
variable {a : ℝ} {q : Window} {J : Finset L} {Tag : Type} {rank : Tag → ℕ}

structure Probes (D : ℝ) where
  a : ℝ
  pos : 0 < a
  q : Window
  f : SpaceTest
  g : SpaceTest
  fits : Window.Fits a q
  bump : WaveTest (NearZero a) f
  window : Mask (spinWindow D) g

theorem probes_at (ha : 0 < a) (D : ℝ) : ∃ P : Probes D, P.a = a := by
  obtain ⟨q,f,hq,hf⟩ := test_pair ha
  obtain ⟨g,hg⟩ := exists_mask (spinWindow_open D)
  exact ⟨⟨a,ha,q,f,g,hq,hf,hg⟩,rfl⟩

def standard (D : ℝ) : Probes D := (probes_at zero_lt_one D).choose

namespace Probes
variable (P : Probes D)

def value (W : Functionals L) (T : Ix → Ix → L) (J : Finset L) :=
  residual W T J P.q.test P.f + (spinValue W T P.g).re

theorem nonnegative (h : W.Covariant R) (A : Current W R) (J : Finset L) :
    0 ≤ P.value W A.T J :=
  add_nonneg (residual_nonneg _ _ _ _ _) (spin_nonneg h A.real P.window)

theorem zero (h : W.Covariant R) (A : Current W R) :
    P.value W A.T J = 0 ↔ residual W A.T J P.q.test P.f = 0 ∧
      ScalarThreshold W.W shiftTest A.T D := by
  rw [value,add_eq_zero_iff_of_nonneg (residual_nonneg _ _ _ _ _)
    (spin_nonneg h A.real P.window),threshold h A.real P.window]

theorem criterion (h : Conditions W R) (A : Current W R) :
    P.value W A.T J = 0 ↔
      Normalized W R A.T J ∧ ScalarThreshold W.W shiftTest A.T D := by
  rw [P.zero h.covariant A,A.exact_criterion h P.pos P.fits P.bump]

theorem independent (h : Conditions W R) (A : Current W R) (P' : Probes D) :
    P.value W A.T J = 0 ↔ P'.value W A.T J = 0 :=
  (P.criterion h A).trans (P'.criterion h A).symm

end Probes

end SpinGap.Pilot.Criterion
