module

public import LawWave
public import TensorWightman.Positive

@[expose] public section

/-! Fourier analysis for the scalar spectral theorem. The factor
2π is kept at the translation argument throughout the construction. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v : E} {S T : Set H4}
namespace Bochner
open scoped FourierTransform

export TensorWightman.QFT.Last.Bochner
  (Test transform scale scale_continuous scale_add scale_neg mode_neg mode_add mode_norm)

lemma mode_cont : Continuous (fun z : H4 × H4 => mode z.1 z.2) := by
  unfold mode
  exact Continuous.cexp (Continuous.mul
    (Complex.continuous_ofReal.comp (continuous_const.mul
      (continuous_fst.inner continuous_snd))) continuous_const)

export TensorWightman.QFT.Last.Bochner (forward inverse)

theorem correlation (f g : Test) (h : ∀ p, g p = conj (f p) * f p) (z : H4) :
    transform g z = ∫ x, conj (transform f x) * transform f (x+z) :=
  TensorWightman.QFT.Last.Bochner.correlation f g h z

end Bochner
end SpinGap.Pilot.Last
