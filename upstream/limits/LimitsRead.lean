module

public import LimitsBound

@[expose] public section

/-! Passage under the Fourier test with no compactness assumption
on the supports of the approximating measures. -/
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

variable {c : ℕ → H4 → ℂ} {d : H4 → ℂ}
    (hc : ∀ n, Continuous (c n)) (hb : ∃ C : ℝ, ∀ n x, ‖c n x‖ ≤ C)
    (hd : ∀ x, Tendsto (fun n => c n x) atTop (𝓝 (d x)))
include hc hb hd

lemma integral_limit (g : SpaceTest) {a : H4 → H4} (ha : Continuous a) :
    Tendsto (fun n => ∫ x, g x * c n (a x)) atTop (𝓝 (∫ x, g x * d (a x))) := by
  obtain ⟨C,hC⟩ := hb
  apply tendsto_integral_of_dominated_convergence (fun x => ‖g x‖ * C)
  · exact fun n => (g.continuous.mul ((hc n).comp ha)).aestronglyMeasurable
  · exact g.integrable.norm.mul_const _
  · intro n
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC n _) (norm_nonneg _)
  · exact Eventually.of_forall fun x => (hd (a x)).const_mul _

theorem reading_limit (g : SpaceTest) :
    Tendsto (fun n => reading g (c n)) atTop (𝓝 (reading g d)) :=
  (Complex.continuous_re.tendsto _).comp (integral_limit hc hb hd g continuous_id)

theorem spectral_limit (hs : ∀ᶠ n in atTop, SpectralZero (c n) S) : SpectralZero d S := by
  intro f hf hu
  exact tendsto_nhds_unique (integral_limit hc hb hd (Bochner.transform f) scale_continuous)
    (tendsto_const_nhds.congr' (hs.mono fun _ he => (he f hf hu).symm))

omit hc hb hd
namespace Approaches
variable (h : Approaches X A w) (hs : ∀ n, Stationary (X n))
include hs

theorem diagonal_read (p : Words L) (g : SpaceTest) :
    Tendsto (fun n => reading g ((X n).coefficient p p)) atTop
      (𝓝 (reading g (h.limit.coefficient p p))) :=
  reading_limit (fun n => (X n).continuous_coefficient p p) (h.uniform hs p) (h.coefficient p p) g

theorem diagonal_zero (p : Words L)
    (he : ∀ᶠ n in atTop, SpectralZero ((X n).coefficient p p) S) :
    SpectralZero (h.limit.coefficient p p) S :=
  spectral_limit (fun n => (X n).continuous_coefficient p p)
    (h.uniform hs p) (h.coefficient p p) he

end Approaches

end SpinGap.Pilot.Limits
