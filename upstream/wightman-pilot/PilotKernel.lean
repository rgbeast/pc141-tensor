module

public import PilotGrowth
public import TensorWightman.Tests

@[expose] public section

/-! Two-point distributions in the same representation as the
translation PVM. Physical momenta and the lower-index Fourier
variables of the analytic construction are related by 'down'. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Corr
open Profile SchwartzIntegral
open Modulation (Test)
open Tensor (P1 only)
open Tube (RawTest)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {P : PVM E} {A : Action E}

export TensorWightman.QFT.Corr (down down_apply)
lemma down_norm (p : Four) : ‖down p‖ = ‖p‖ := by
  have e (i : Fin 1) : ‖down p i‖ = ‖p‖ := by rw [down_apply,Prod.norm_def,Prod.norm_def p]; simp only [norm_neg]
  exact le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => (e i).le)
    ((e 0).symm.le.trans (norm_le_pi_norm _ _))

export TensorWightman.QFT.Corr (down_future onMom onCov onMom_apply onCov_apply onCov_down)

variable (F : P.Family) (D G : Test →L[ℂ] E)
def density (x : F.X) := ⟪F.amplitude D x,F.amplitude G x⟫_ℂ
lemma dens_meas : Measurable (density F D G) :=
  (continuous_fst.inner continuous_snd).measurable.comp
    ((F.amplitude_meas D).prodMk (F.amplitude_meas G))

def part (f : RawTest 1) (x : F.X) := f (down (F.momentum x)) * density F D G x
lemma part_meas (f : RawTest 1) : Measurable (part F D G f) :=
  (f.continuous.measurable.comp (down.continuous.measurable.comp F.measurable)).mul
    (dens_meas F D G)

def major (k : ℕ) (x : F.X) := ‖density F D G x‖ / (1 + ‖F.momentum x‖)^k

def cost (k : ℕ) (f : RawTest 1) := (2:ℝ)^k * (sn 0 0 f + sn k 0 f)

lemma cost_cont (k : ℕ) : Continuous (cost k) :=
  continuous_const.mul ((sn_cont 0 0).add (sn_cont k 0))

lemma decay (k : ℕ) (f : RawTest 1) (p : P1) :
    (1+‖p‖)^k * ‖f p‖ ≤ cost k f := by
  unfold cost
  rcases le_total ‖p‖ 1 with h|h
  · exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) k)
      ((SchwartzMap.norm_le_seminorm ℂ f p).trans
        (le_add_of_nonneg_right (apply_nonneg _ _))) (norm_nonneg _) (by positivity)
  · apply (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖p‖)
        (by linarith : 1+‖p‖ ≤ 2 * ‖p‖) k) (norm_nonneg (f p))).trans
    rw [mul_pow,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hh := SchwartzMap.le_seminorm ℂ k 0 f p
    rw [norm_iteratedFDeriv_zero] at hh
    exact hh.trans (le_add_of_nonneg_left (apply_nonneg _ _))

lemma bound (k : ℕ) (f : RawTest 1) (x : F.X) :
    ‖part F D G f x‖ ≤ cost k f * major F D G k x := by
  rw [part,norm_mul,major,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm _ ((1+_)^k),
    ← mul_assoc,← down_norm (F.momentum x)]
  exact mul_le_mul_of_nonneg_right (decay _ _ _) (norm_nonneg _)

def Finite := ∃ k, Integrable (major F D G k) F.measure

variable {D G}
theorem finite (h : A.Represents P.μ) (hp : P.Positive) (hd : Intertwines A D)
    (hg : Intertwines A G) : Finite F D G :=
  Growth.mixed F h hp hd hg

variable {F}
lemma integrate (H : Finite F D G) (f : RawTest 1) : Integrable (part F D G f) F.measure := by
  obtain ⟨k,hk⟩ := H
  exact (hk.const_mul (cost k f)).mono' (part_meas F D G f).aestronglyMeasurable
    (ae_of_all _ (bound F D G k f))

def linear (H : Finite F D G) : RawTest 1 →ₗ[ℂ] ℂ where
  toFun f := ∫ x, part F D G f x ∂F.measure
  map_add' f g := by
    rw [← integral_add (integrate H f) (integrate H g)]
    apply integral_congr_ae
    filter_upwards with x
    exact add_mul _ _ _
  map_smul' c f := by
    rw [RingHom.id_apply,← integral_smul]
    apply integral_congr_ae
    filter_upwards with x
    exact mul_assoc _ _ _

def W (H : Finite F D G) : Dist 1 where
  toLinearMap := linear H
  cont := by
    obtain ⟨k,hk⟩ := (show Finite F D G from H)
    apply continuous_of_continuousAt_zero (linear H)
    rw [ContinuousAt,map_zero]
    apply squeeze_zero_norm (a := fun f => cost k f * ∫ x, major F D G k x ∂F.measure)
    · intro f
      rw [← integral_const_mul]
      exact norm_integral_le_of_norm_le (hk.const_mul _) (ae_of_all _ (bound F D G k f))
    · simpa [cost] using! ((cost_cont k).tendsto (0 : RawTest 1)).mul_const
        (∫ x, major F D G k x ∂F.measure)

lemma W_apply (H : Finite F D G) (f : RawTest 1) :
    W H f = ∫ x, f (down (F.momentum x)) * density F D G x ∂F.measure := rfl

theorem eqOn (H : Finite F D G) (hp : P.Positive) {f g : RawTest 1}
    (he : EqOn f g (causal 1)) :
    W H f = W H g := by
  rw [W_apply,W_apply]
  apply integral_congr_ae
  filter_upwards [F.supported closed_cone.measurableSet hp] with x hx
  rw [he (down_future hx)]

theorem support (H : Finite F D G) (hp : P.Positive) :
    Carriers.OnCompact (causal 1) (W H) := by
  intro f _ hz
  rw [← (W H).map_zero]
  exact eqOn H hp fun _ hx => (hz _ hx).eq_of_nhds

/-- The distribution is determined by the actual smeared vectors
and the product of the two test functions on the physical spectrum. -/
theorem pair (H : Finite F D G) (h : A.Represents P.μ) (hp : P.Positive)
    (hd : Intertwines A D) (hg : Intertwines A G)
    (f g : Test) (k : RawTest 1)
    (he : ∀ p ∈ cone, k (down p) = conj (f p) * g p) :
    W H k = ⟪D f,G g⟫_ℂ := by
  rw [W_apply,F.pair]
  apply integral_congr_ae
  filter_upwards [F.supported closed_cone.measurableSet hp,F.value h hp hd f,
    F.value h hp hg g] with x hx hv hw
  rw [he _ hx,hv,hw,density]
  change _ = ⟪f (F.momentum x) • F.amplitude D x,g (F.momentum x) • F.amplitude G x⟫_ℂ
  rw [inner_smul_left,inner_smul_right,mul_assoc]

end SpinGap.Pilot.Corr
