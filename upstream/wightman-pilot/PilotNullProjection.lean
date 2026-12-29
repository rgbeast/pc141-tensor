module

public import PilotLieDerivative
public import TensorWightman.Fields

@[expose] public section

/-! Project single field vectors onto the zero-mass shell. The boosts
still act by the same finite-dimensional tensor law. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Null
open Profile Flux
open Modulation (Test)
open Fields (Index Args)
open Source (light light_meas)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {s : Spectral E} {I Tag : Type} {r : Tag → ℕ}

def Q (s : Spectral E) := s.P.P light
abbrev F (s : Spectral E) : PVM.Family s.P := TensorWightman.QFT.Null.F s
def region (s : Spectral E) := (F s).momentum ⁻¹' light
def μ (s : Spectral E) := (F s).measure.restrict (region s)

lemma inv_eq (p : Four) : Polarization.mass2 (KL.lower p) = mink p p := by
  rw [Polarization.mass2_eq]
  simp [KL.lower,mink,Pairing.dot]
  ring

lemma preimage_light (b : Space3) : boost b ⁻¹' light = light := by
  ext p
  simp only [light,mem_preimage,mem_ofPred_eq,inv_eq,isometry]

lemma measurable (s : Spectral E) : MeasurableSet (region s) :=
  (F s).measurable light_meas

lemma future (s : Spectral E) : ∀ᵐ x ∂μ s, (F s).momentum x ∈ cone :=
  ae_restrict_of_ae ((F s).supported closed_cone.measurableSet s.positive)

lemma null (s : Spectral E) :
    ∀ᵐ x ∂μ s, mink ((F s).momentum x) ((F s).momentum x) = 0 := by
  filter_upwards [ae_restrict_mem (measurable s)] with x hx
  rw [← inv_eq]
  exact hx

lemma boost_comm (s : Spectral E) (b : Space3) (v : E) :
    Action.V s.A b (Q s v) = Q s (Action.V s.A b v) := by
  have he := PVM.covariance s.P s.coefficients b light_meas
  rw [preimage_light] at he
  have h : Q s v = Action.V s.A (-b) (Q s (Action.V s.A b v)) := congrArg (fun f => f v) he
  rw [h]
  simpa only [neg_neg] using! Action.boost_inverse s.A (-b) (Q s (Action.V s.A b v))

lemma trans_comm (s : Spectral E) (q : Four) (v : E) :
    s.A.T q (Q s v) = Q s (s.A.T q v) := by
  apply (F s).inject
  filter_upwards [(F s).translate s.coefficients q (Q s v),
    (F s).projection light_meas v, (F s).projection light_meas (s.A.T q v),
    (F s).translate s.coefficients q v] with x ht hv hv' ht'
  rw [ht,Q,hv,hv']
  by_cases hx : x ∈ (F s).momentum ⁻¹' light
  · rw [indicator_of_mem hx,indicator_of_mem hx,ht']
  · rw [indicator_of_notMem hx,indicator_of_notMem hx,mul_zero]

def cut (V : Corr.Vectors s I) : Corr.Vectors s I where
  D := fun i => (Q s).comp (V.D i)
  cov := by
    intro i q f k he
    rw [ContinuousLinearMap.comp_apply,V.cov i q f k he,ContinuousLinearMap.comp_apply,trans_comm]

lemma cut_boost (V : Corr.Vectors s (Index r)) (h : V.Boosts) : (cut V).Boosts := by
  intro d a i f
  change Action.V s.A _ (Q s (V.D i _)) = _
  rw [boost_comm,h d a i f]
  simp only [Corr.Vectors.pol,map_sum,_root_.map_smul]
  rfl

lemma restricted_amp (D : Test →L[ℂ] E) :
    ∀ᵐ x ∂(F s).measure,
      (F s).amplitude ((Q s).comp D) x = (region s).indicator ((F s).amplitude D) x := by
  filter_upwards [(F s).projection light_meas (D heat)] with x hx
  change _ * (F s).ψ (s.P.P light (D heat)) x = _
  rw [hx,show (F s).momentum ⁻¹' light = region s from rfl]
  by_cases hy : x ∈ region s
  · rw [indicator_of_mem hy,indicator_of_mem hy]
    rfl
  · rw [indicator_of_notMem hy,indicator_of_notMem hy,mul_zero]

lemma integrable_part (V : Corr.Vectors s I) (i j : I) (f : Tube.RawTest 1) :
    Integrable (Corr.part (F s) (V.D i) (V.D j) f) (μ s) :=
  (Corr.integrate (Corr.finite (F s) s.coefficients s.positive (V.cov i) (V.cov j)) f).restrict

lemma restricted (V : Corr.Vectors s I) (i j : I) (f : Tube.RawTest 1) :
    (cut V).kernel i j f = ∫ x, Corr.part (F s) (V.D i) (V.D j) f x ∂μ s := by
  rw [μ,← integral_indicator (measurable s)]
  change (∫ x, Corr.part (F s) ((Q s).comp (V.D i)) ((Q s).comp (V.D j)) f x
    ∂(F s).measure) = _
  apply integral_congr_ae
  filter_upwards [restricted_amp (s := s) (V.D i), restricted_amp (s := s) (V.D j)]
    with x hi hj
  rw [Corr.part,Corr.density,hi,hj]
  by_cases hy : x ∈ region s
  · rw [indicator_of_mem hy,indicator_of_mem hy,indicator_of_mem hy]
    rfl
  · rw [indicator_of_notMem hy,indicator_of_notMem hy,indicator_of_notMem hy,
      inner_zero_left,mul_zero]

lemma polar_cov (V : Corr.Vectors s (Index r)) (h : V.Boosts)
    (d : Axis) (a : ℝ) (u w : Args r) (f : Tube.RawTest 1) :
    Fields.polar (cut V).kernel u w (pull (d.lift 1 a) f) =
      Fields.polar (cut V).kernel (Fields.realBoost d a u) (Fields.realBoost d a w) f := by
  rw [Fields.polar_apply,Fields.realBoost,Fields.expand_polar _ (Fields.expand_lor d a)]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  exact congrArg _ ((cut V).covariance (cut_boost V h) d a _ _ f)

end SpinGap.Pilot.Null
