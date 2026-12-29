module

public import LawWave
public import TensorWightman.Bochner

@[expose] public section

/-! Fourier uniqueness for two integrable complex densities on
possibly different measures, including singular scalar subspaces. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {M : Motion E} {μ ν : Measure H4} {u v : E} {S T : Set H4}

variable {f g : H4 → ℂ}
open scoped FourierTransform

lemma weighted_inversion [IsFiniteMeasure μ] (hf : Integrable f μ)
    (a : SchwartzMap H4 ℂ) :
    (∫ p, f p * a p ∂μ) =
      ∫ x, (∫ p, f p * mode x p ∂μ) * (FourierTransform.fourierCLE ℂ (SchwartzMap _ ℂ) a) x :=
  TensorWightman.QFT.Last.weighted_inversion hf a

theorem weighted_eq [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hf : Integrable f μ) (hg : Integrable g ν)
    (he : ∀ x, (∫ p, f p * wave x p ∂μ) = ∫ p, g p * wave x p ∂ν)
    (hS : MeasurableSet S) : (∫ p in S, f p ∂μ) = ∫ p in S, g p ∂ν :=
  TensorWightman.QFT.Last.weighted_eq hf hg he hS

end SpinGap.Pilot.Last
