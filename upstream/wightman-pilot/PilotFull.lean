module

public import PilotMassLaw

@[expose] public section

/-! The unprojected Gram tensor and its covariant distribution. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Full
open Null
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

theorem transverse (hs : Stress.symmetric O) (hc : Stress.conserved O) :
    ∀ᵐ x ∂(F s).measure, Lie.transverse ((F s).momentum x) (t O x) := by
  filter_upwards [Source.conserved (F s) s.coefficients s.positive
    (Stress.laws O hs hc)] with x hx
  constructor
  · intro u v
    rw [t_apply,t_apply,Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [A,A,hs j i,mul_comm]
  · intro v
    rw [t_apply,Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    have he : (∑ i, ↑(entry ((F s).momentum x) i) * A O x i j) = 0 := by
      simp only [entry_lower,Complex.ofReal_mul]
      exact hx j
    rw [← mul_zero (↑(entry v j):ℂ),← he,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.real_smul,Complex.ofReal_mul]
    ring

lemma polar_cov (V : Corr.Vectors s (Index r)) (h : V.Boosts)
    (d : Axis) (a : ℝ) (u w : Args r) (f : Tube.RawTest 1) :
    Fields.polar V.kernel u w (pull (d.lift 1 a) f) =
      Fields.polar V.kernel (Fields.realBoost d a u) (Fields.realBoost d a w) f := by
  rw [Fields.polar_apply,Fields.realBoost,Fields.expand_polar _ (Fields.expand_lor d a)]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  exact congrArg _ (V.covariance h d a _ _ f)

lemma term_int (u v w z : Four) (f : Tube.RawTest 1) (a b : Choices) :
    Integrable (term O u v w z f a b) (F s).measure :=
  (Corr.integrate (Corr.finite (F s) s.coefficients s.positive
    (O.vectors.cov (idx a)) (O.vectors.cov (idx b))) f).const_mul _

lemma packet_int (u v w z : Four) (f : Tube.RawTest 1) :
    Integrable (packet O u v w z f) (F s).measure := by
  rw [show packet O u v w z f = _ from funext (expand O u v w z f)]
  exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    term_int O _ _ _ _ _ a b

theorem packet_apply (u v w z : Four) (f : Tube.RawTest 1) :
    Fields.polar O.vectors.kernel (pair u v) (pair w z) f =
      ∫ x, packet O u v w z f x ∂(F s).measure := by
  rw [Fields.polar_apply]
  simp only [expand]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _
    (fun b _ => term_int O u v w z f a b))]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_finsetSum _ (fun b _ => term_int O u v w z f a b)]
  apply Finset.sum_congr rfl
  intro b _
  simp only [term,integral_const_mul]
  rfl

theorem local_finite : Lie.LocallyFinite (F s).measure (F s).momentum (t O) := by
  intro u v w z r
  obtain ⟨f,hf⟩ := Growth.exists_cut (Y := Four) r
  apply ((packet_int O u v w z (Corr.onCov f)).re.restrict).congr
  filter_upwards [ae_restrict_mem (Lie.measurable_ball (F s).measurable r)] with x hx
  rw [packet,Corr.onCov_down,hf _ hx,one_mul,Lie.density,Lie.M,real_inner_eq_re_inner ℂ]

lemma identify (u v w z : Four) {f : Four → ℝ} (g : Tube.RawTest 1)
    (hg : ∀ p, g (Corr.down p) = (f p : ℂ)) :
    Lie.W (F s).measure (F s).momentum (t O) f u v w z =
    RCLike.re (Fields.polar O.vectors.kernel (pair u v) (pair w z) g) := by
  rw [packet_apply,← integral_re (packet_int O u v w z g)]
  apply integral_congr_ae
  filter_upwards with x
  rw [packet,hg,Lie.integrand,Lie.density,Lie.M,real_inner_eq_re_inner ℂ]
  simp [RCLike.re_to_complex]

theorem covariant (h : O.Tensorial) : Lie.Covariant (F s).measure (F s).momentum (t O) := by
  intro i a f hf u v w z
  have he : ∀ p, pull ((axis i).lift 1 (-a)) (liftTest hf) (Corr.down p) = ↑((f ∘ flow i a) p) := by
    intro p
    change liftTest hf ((axis i).lift 1 (-a) (Corr.down p)) = _
    rw [change_variables,liftTest_apply]
    rfl
  rw [identify O u v w z _ he,polar_cov O.vectors (O.boosts h),pair_flow,pair_flow,
    identify O _ _ _ _ _ (liftTest_apply hf)]

variable (h : O.Tensorial) (hs : Stress.symmetric O) (hc : Stress.conserved O)

theorem reads : Mass.Reads (Stress.fromOperators O h hs hc).R (t O) := by
  intro x u v
  erw [t_apply,KL.read]
  simp only [Complex.real_smul,Complex.ofReal_mul]
  rfl

def rho := Mass.rho (F s).measure (F s).momentum (t O)
def sigma := Mass.sigma (F s).measure (F s).momentum (t O)

lemma momentum :
    (Stress.fromOperators O h hs hc).R.momentum = (F s).momentum := by
  funext x
  unfold StressInput.R
  exact Source.momentum _ _ _ _ _ x

theorem law : KL.Law (Stress.fromOperators O h hs hc).R (rho O) (sigma O) := by
  have l := Mass.law (reads O h hs hc)
  rw [momentum O h hs hc] at l
  exact l (local_finite O) (covariant O h) (transverse O hs hc)

include h hs hc in
theorem threshold {D : ℝ} (hD : 0 < D) :
    Source.Absent s.P (Stress.D O) (Ioo 0 D) ↔
      sigma O {q | 0 < Polarization.mass2 (KL.lower q) ∧ Polarization.mass2 (KL.lower q) < D^2} = 0 := by
  exact ((Stress.fromOperators O h hs hc).threshold measurableSet_Ioo).symm.trans
    ((law O h hs hc).condition hD)

open Diagonal

/-- Stage I with the usual positive-mass spin-two coefficient constructed
from the original operators. Only the many-field package remains. -/
theorem gap (w : (Stress.fromOperators O h hs hc).Remaining)
    {H : E →ₗ.[ℂ] E} (hh : Generator.Generates s.A H) {D : ℝ} (hD : 0 < D)
    (ht : sigma O {q | 0 < Polarization.mass2 (KL.lower q) ∧ Polarization.mass2 (KL.lower q) < D^2} = 0) :
    IsSelfAdjoint H ∧ H.IsClosed ∧ Dense (H.domain : Set E) ∧
    s.P.P (Prod.fst ⁻¹' Ioo 0 (D/2)) = 0 ∧
    (∀ z ∈ reducedSpectrum H s.o, z.im = 0 ∧ D/2 ≤ z.re) :=
  Stress.conditional_gap O h hs hc w hh hD ((threshold O h hs hc hD).mpr ht)

end SpinGap.Pilot.Full
