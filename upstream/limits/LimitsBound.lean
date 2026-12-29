module

public import LimitsSymmetry

@[expose] public section

/-! Control of diagonal correlations without assuming a common
representation. Translation invariance of the diagonal Gram entries suffices. -/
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

def Stationary (W : Functionals L) :=
  ∀ x p, W.kernel (shiftWord x p) (shiftWord x p) = W.kernel p p

theorem stationary (h : W.Covariant R) : Stationary W := by
  intro x p
  simpa only [Labels.act_move] using! (h.gram (Frame.move x) p p).symm

lemma kernel_norm (W : Functionals L) (p : Words L) :
    ‖W.kernel p p‖ = ‖W.space.vectors.ket p‖^2 := by
  rw [← W.space.vectors.gram,inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow,
      RCLike.norm_ofReal,abs_of_nonneg (sq_nonneg _)]

lemma stationary_bound (hs : Stationary W) (p : Words L) (x : H4) :
    ‖W.coefficient p p x‖ ≤ ‖W.kernel p p‖ := by
  let Y := W.space.vectors
  have he : ‖Y.ket (shiftWord x p)‖ = ‖Y.ket p‖ :=
    by
      have he' := congrArg (fun z : ℂ => Real.sqrt ‖z‖) (hs x p)
      simpa only [kernel_norm,Real.sqrt_sq (norm_nonneg _)] using! he'
  rw [TensorWightman.QFT.Reconstruction.Functionals.coefficient,← Y.gram,kernel_norm]
  exact (norm_inner_le_norm _ _).trans_eq (by rw [he,sq])

theorem Approaches.uniform (h : Approaches X A w) (hs : ∀ n, Stationary (X n)) (p : Words L) :
    ∃ C : ℝ, ∀ n x, ‖(X n).coefficient p p x‖ ≤ C := by
  obtain ⟨C,hC⟩ := (h.kernel_limit p p).norm.bddAbove_range
  exact ⟨C,fun n x => (stationary_bound (hs n) p x).trans (hC (mem_range_self n))⟩

end SpinGap.Pilot.Limits
