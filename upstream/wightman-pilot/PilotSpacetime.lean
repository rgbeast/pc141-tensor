module

public import PilotCurlAxes
public import PilotAdapter
public import TensorWightman.Fields

@[expose] public section

/-! Convert conservation in spacetime into the frequency identity on
the vacuum. The minus sign and the normalization of the Fourier
transform are fixed explicitly. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Wightman
open Profile
open Last (pos mom Data)
open Corr (SpaceTest)
open Flux (Ix)
open Null (U entry)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {s : Spectral E} {d : Data E} {L : Type} [AddCommGroup L] [Module ℂ L]

open scoped FourierTransform
open Corr (fromMom freq)
open Source (times)
open Modulation (Test)

export TensorWightman.QFT.Wightman (component derivative momentum_derivative)

open Stress (System label)
variable (O : System s)

def Symmetric : Prop := ∀ i j f, O.fieldVec (label i j) f = O.fieldVec (label j i) f

def Conserved : Prop := ∀ j f,
  (∑ i, (Polarization.sign i : ℂ) • O.fieldVec (label i j) (derivative i f)) = 0

lemma symmetric (h : Symmetric O) : Stress.symmetric O := by
  intro i j
  apply ContinuousLinearMap.ext
  exact fun f => h i j (fromMom f)

theorem conserved (h : Conserved O) : Stress.conserved O := by
  intro j f
  have he := h j (fromMom f)
  simp only [momentum_derivative,_root_.map_smul,smul_comm (↑(Polarization.sign _) : ℂ)
    (-Complex.I),← Finset.smul_sum] at he
  exact (smul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)

export TensorWightman.QFT.Wightman
  (ordered adapt original adapt_apply original_apply adapt_original original_adapt adapt_adj
   partialLast)

lemma adapt_derivative (i : Ix) (f : SpaceTest) :
    adapt (derivative i f) = partialLast i (adapt f) := by
  apply SchwartzMap.ext
  intro x
  change fderiv ℝ f (ordered x) (coords (U i)) = fderiv ℝ (⇑f ∘ ordered) x (pos (U i))
  rw [((f.differentiableAt (x := ordered x)).hasFDerivAt.comp x ordered.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply]
  change _ = fderiv ℝ f _ (coords (pos.symm (pos (U i))))
  rw [pos.symm_apply_apply]

export TensorWightman.QFT.Wightman
  (Separate support_adapt separate imageOf linear_boost translate boost_image translate_image)
end SpinGap.Pilot.Wightman
