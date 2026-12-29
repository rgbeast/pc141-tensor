module

public import ShellBound

@[expose] public section

/-! Squared amplitudes give finite laws. The complex form is linear in
the second variable, consistently with the reconstructed scalar product. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Shell
open Profile Last Last.Bochner
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedAddCommGroup Z] {f g : X → ℂ}

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure X} [μ.HasTemperateGrowth]

def gram (μ : Measure X) (f g : X → ℂ) := ∫ x, conj (f x) * g x ∂μ
def weighted (μ : Measure X) (f : X → ℂ) :=
  μ.withDensity (fun x => ENNReal.ofReal (‖f x‖^2))

lemma Rapid.cross (hf : Rapid f) (hg : Rapid g) (μ : Measure X) [μ.HasTemperateGrowth] :
    Integrable (fun x => conj (f x) * g x) μ :=
  (hf.conjugate.mul hg).integrable μ

lemma Rapid.squared (hf : Rapid f) (μ : Measure X) [μ.HasTemperateGrowth] :
    Integrable (fun x => ‖f x‖^2) μ := by
  simpa only [norm_mul,RCLike.norm_conj,pow_two] using! (hf.cross hf μ).norm

lemma Rapid.finite (hf : Rapid f) (μ : Measure X) [μ.HasTemperateGrowth] :
    IsFiniteMeasure (weighted μ f) := by
  apply isFiniteMeasure_withDensity
  rw [← ofReal_integral_eq_lintegral_ofReal (hf.squared μ) (ae_of_all _ fun x => sq_nonneg _)]
  exact ENNReal.ofReal_ne_top

omit [SecondCountableTopology X] [μ.HasTemperateGrowth] in
lemma weighted_eval (hf : Continuous f) (g : X → ℂ) :
    (∫ x, g x ∂weighted μ f) = ∫ x, conj (f x) * (f x * g x) ∂μ := by
  apply (integral_withDensity_eq_integral_smul (hf.norm.fun_pow 2).measurable.real_toNNReal g).trans
  apply integral_congr_ae
  filter_upwards with x
  rw [NNReal.smul_def,Real.coe_toNNReal _ (sq_nonneg _),Complex.real_smul,
    ← mul_assoc,mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq]

omit [SecondCountableTopology X] [μ.HasTemperateGrowth] in
lemma weighted_char (hf : Continuous f) {q : X → H4} (hq : Continuous q) (a : H4) :
    charFun ((weighted μ f).map q) a = gram μ f (fun x => Last.wave a (q x) * f x) := by
  change (∫ p, Last.wave a p ∂(weighted μ f).map q) = _
  rw [integral_map hq.measurable.aemeasurable (wave_fixed a).aestronglyMeasurable,weighted_eval hf]
  exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [mul_comm (f x)])

lemma gram_sub {u v : X → ℂ} (hf : Rapid f) (hg : Rapid g) (hu : Rapid u) (hv : Rapid v) :
    gram μ (fun x => f x - g x) (fun x => u x - v x) =
      (gram μ f u - gram μ f v) - (gram μ g u - gram μ g v) := by
  unfold gram
  rw [← integral_sub (hf.cross hu μ) (hf.cross hv μ),
    ← integral_sub (hg.cross hu μ) (hg.cross hv μ)]
  refine Eq.trans ?_ (integral_sub ((hf.cross hu μ).sub (hf.cross hv μ))
    ((hg.cross hu μ).sub (hg.cross hv μ)))
  apply integral_congr_ae
  filter_upwards with x
  simp only [map_sub,sub_mul,mul_sub]
  ring

end SpinGap.Pilot.Shell
