module

public import PilotNullTensor

@[expose] public section

/-! Identify each mixed weight on the restricted measure with the
kernel of the projected operator vectors. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Null
open Profile
open Flux (Ix)
open Modulation (Test)
open Fields (Index Args)
open Source (light light_meas)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {s : Spectral E} {I Tag : Type} {r : Tag → ℕ}
open Stress (System rank label)
open Lie (J K coord dir axis flow)
variable (O : System s)

def packet (u v w z : Four) (f : Tube.RawTest 1) (x : (F s).X) : ℂ :=
  f (Corr.down ((F s).momentum x)) * ⟪t O x u v,t O x w z⟫_ℂ

def term (u v w z : Four) (f : Tube.RawTest 1) (a b : Choices) (x : (F s).X) :=
  Fields.weight (pair u v) a * Fields.weight (pair w z) b *
    Corr.part (F s) (O.vectors.D (idx a)) (O.vectors.D (idx b)) f x

lemma expand (u v w z : Four) (f : Tube.RawTest 1) (x : (F s).X) :
    packet O u v w z f x = ∑ a : Choices, ∑ b : Choices, term O u v w z f a b x := by
  rw [packet,t_choices O _ u v,t_choices O _ w z,sum_inner]
  simp only [Finset.mul_sum,inner_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have h (a b : ℝ) (u v : ℂ) : ⟪(a:ℂ)*u,(b:ℂ)*v⟫_ℂ = ↑a * (↑b * ⟪u,v⟫_ℂ) := by
    rw [← smul_eq_mul,← smul_eq_mul,inner_smul_left,
      inner_smul_right,Complex.conj_ofReal]
  simp only [term,Corr.part,Corr.density,pair_weight,h]
  ring

lemma term_int (u v w z : Four) (f : Tube.RawTest 1) (a b : Choices) :
    Integrable (term O u v w z f a b) (μ s) :=
  (integrable_part O.vectors (idx a) (idx b) f).const_mul _

lemma packet_int (u v w z : Four) (f : Tube.RawTest 1) :
    Integrable (packet O u v w z f) (μ s) := by
  rw [show packet O u v w z f = _ from funext (expand O u v w z f)]
  exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    term_int O _ _ _ _ _ a b

theorem packet_apply (u v w z : Four) (f : Tube.RawTest 1) :
    Fields.polar (cut O.vectors).kernel (pair u v) (pair w z) f =
      ∫ x, packet O u v w z f x ∂μ s := by
  rw [Fields.polar_apply]
  simp only [expand]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _
    (fun b _ => term_int O u v w z f a b))]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_finsetSum _ (fun b _ => term_int O u v w z f a b)]
  apply Finset.sum_congr rfl
  intro b _
  rw [restricted,← integral_const_mul]
  rfl

theorem local_finite : Lie.LocallyFinite (μ s) (F s).momentum (t O) := by
  intro u v w z r
  obtain ⟨f,hf⟩ := Growth.exists_cut (Y := Four) r
  apply ((packet_int O u v w z (Corr.onCov f)).re.restrict).congr
  filter_upwards [ae_restrict_mem (Lie.measurable_ball (F s).measurable r)] with x hx
  rw [packet,Corr.onCov_down,hf _ hx,one_mul,Lie.density,Lie.M,real_inner_eq_re_inner ℂ]

def liftTest {f : Four → ℝ} (h : Lie.Good f) : Tube.RawTest 1 :=
  Corr.onCov (testOfCompact (Complex.ofReal ∘ f) (Complex.ofRealCLM.contDiff.comp h.smooth)
    (h.compact.comp_left Complex.ofReal_zero))

lemma liftTest_apply {f : Four → ℝ} (h : Lie.Good f) (p : Four) :
    liftTest h (Corr.down p) = (f p : ℂ) := Corr.onCov_down _ _

lemma identify (u v w z : Four) {f : Four → ℝ} (g : Tube.RawTest 1)
    (hg : ∀ p, g (Corr.down p) = (f p : ℂ)) :
    Lie.W (μ s) (F s).momentum (t O) f u v w z =
    RCLike.re (Fields.polar (cut O.vectors).kernel (pair u v) (pair w z) g) := by
  rw [packet_apply,← integral_re (packet_int O u v w z g)]
  apply integral_congr_ae
  filter_upwards with x
  rw [packet,hg,Lie.integrand,Lie.density,Lie.M,real_inner_eq_re_inner ℂ]
  simp [RCLike.re_to_complex]

theorem covariant (h : O.Tensorial) : Lie.Covariant (μ s) (F s).momentum (t O) := by
  intro i a f hf u v w z
  have he : ∀ p, pull ((axis i).lift 1 (-a)) (liftTest hf) (Corr.down p) = ↑((f ∘ flow i a) p) := by
    intro p
    change liftTest hf ((axis i).lift 1 (-a) (Corr.down p)) = _
    rw [change_variables,liftTest_apply]
    rfl
  rw [identify O u v w z _ he,polar_cov _ (O.boosts h),pair_flow,pair_flow,
    identify O _ _ _ _ _ (liftTest_apply hf)]

end SpinGap.Pilot.Null
