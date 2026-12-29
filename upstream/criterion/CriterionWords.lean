module

public import CriterionDetect

@[expose] public section

/-! Application to diagonal words and mixed one-field vectors. The
only symmetry input used here is covariance of the vacuum functional. -/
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

variable (V) (h : W.Covariant R)
include h

lemma orbit_regular (u : E) : Regular (V.motion h) u := by
  apply V.total.regular
  intro p
  rw [V.coefficient h]
  exact (W.continuous_coefficient p p).continuousAt

omit h [CompleteSpace E] in
lemma weight_integrable (hv : Regular M v) (u : E) (g : SpaceTest) :
    Integrable (fun x => g x * pair M u v x) := by
  apply (g.integrable.norm.mul_const (‖u‖ * ‖v‖)).mono'
    (g.continuous.fun_mul (pair_cont _ hv)).aestronglyMeasurable
  filter_upwards with x
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (pair_le _ _ _ _) (norm_nonneg _)

theorem word_nonneg (hg : Mask S g) (l : Words L) :
    0 ≤ reading g (W.coefficient l l) := by
  let Y := W.space.vectors
  rw [← Y.coefficient h]
  exact hg.nonnegative (orbit_regular Y h _)

theorem word_zero (hg : Mask S g) (l : Words L) :
    reading g (W.coefficient l l) = 0 ↔ SpectralZero (W.coefficient l l) S := by
  let Y := W.space.vectors
  rw [← Y.coefficient h]
  exact hg.detects (orbit_regular Y h _)

lemma pair_eq (hB : W.A B = B) (C : L) (i j : Ix) (x : H4) :
    pairRead W.W shiftTest x B C i j =
      pair (V.motion h) (V.ket [(B,pulse i)]) (V.ket [(C,pulse j)]) x := by
  rw [pair,V.translate,V.gram,TensorWightman.QFT.Reconstruction.Functionals.kernel]
  simp [dagger,shiftWord,hB,pairRead]

lemma pair_integrable (hB : W.A B = B) (C : L) (i j : Ix) (g : SpaceTest) :
    Integrable (fun x => g x * pairRead W.W shiftTest x B C i j) := by
  let Y := W.space.vectors
  simp_rw [pair_eq Y h hB]
  exact weight_integrable (orbit_regular Y h _) _ _

end SpinGap.Pilot.Criterion
