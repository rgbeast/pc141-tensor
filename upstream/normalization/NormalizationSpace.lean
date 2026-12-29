module

public import NormalizationProfile

@[expose] public section

/-! Exact Fourier normalization of any compact spatial cutoff.
The dual volume constant cancels the shell factor (2π)⁻³. -/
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

open scoped FourierTransform
def profile (q : Window) : SchwartzMap Pairing.V ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ Exchange.toPosition.symm
    (ChargeBoundary.toTest q.b q.regular q.bounded)

lemma profile_at (q : Window) (y : Space3) :
    profile q (Pairing.position y) = (q.b y : ℂ) := by
  change (q.b (Exchange.toPosition.symm (Exchange.toPosition y)) : ℂ) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

lemma space_inverse (q : Window) (k : Space3) :
    space q k = Complex.ofReal ((2*Real.pi)^3) * Pairing.inverse (profile q) (Pairing.vec k) := by
  refine Eq.trans (b := Pairing.positive (profile q) k) ?_ ((Pairing.positive_eq _ _).trans Complex.real_smul)
  apply integral_congr_ae
  filter_upwards with y
  rw [profile_at,osc,mul_comm _ I]

lemma space_coordinates (q : Window) (x : Pairing.V) :
    space q (Pairing.coords x) = Complex.ofReal ((2*Real.pi)^3) * Pairing.inverse (profile q) x := by
  rw [space_inverse,show Pairing.vec (Pairing.coords x) = x from
    Pairing.basisChange.symm_apply_apply _]

lemma space_cont (q : Window) : Continuous (space q) := by
  have he : space q = fun k => Complex.ofReal ((2*Real.pi)^3) *
      Pairing.inverse (profile q) (Pairing.basisChange.symm k) := funext (space_inverse q)
  rw [he]
  exact continuous_const.mul ((Pairing.inverse _).continuous.comp Pairing.basisChange.symm.continuous)

lemma space_int (q : Window) : Integrable (space q) dx := by
  rw [← Pairing.measure_coords.integrable_comp (space_cont q).aestronglyMeasurable]
  simp only [comp_def,space_coordinates]
  exact (Pairing.inverse _).integrable.const_mul _

lemma profile_int (q : Window) :
    (∫ x, Pairing.inverse (profile q) x) = profile q 0 := by
  have e := ContinuousLinearEquiv.apply_symm_apply (FourierTransform.fourierCLE ℂ (SchwartzMap _ ℂ)) (profile q)
  have h := DFunLike.congr_fun e 0
  change 𝓕 (⇑(Pairing.inverse (profile q))) 0 = _ at h
  rw [Real.fourier_eq'] at h
  simpa using! h

theorem space_mass (q : Window) (h : q.b 0 = 1) :
    (∫ z, space q z ∂dx) = Complex.ofReal ((2*Real.pi)^3) := by
  have hm : MeasurableEmbedding Pairing.coords :=
    (show Continuous Pairing.coords from Pairing.basisChange.continuous).measurableEmbedding
      Pairing.basisChange.injective
  have hz : Pairing.position 0 = 0 := map_zero Exchange.toPosition
  have h₀ := profile_at q 0
  rw [hz,h,Complex.ofReal_one] at h₀
  rw [← Pairing.measure_coords.integral_comp hm (space q)]
  simp only [space_coordinates,integral_const_mul,profile_int,h₀,mul_one]

end SpinGap.Pilot.Normalization
