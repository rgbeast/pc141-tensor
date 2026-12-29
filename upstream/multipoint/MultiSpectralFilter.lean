module

public import MultiFlags

@[expose] public section

/-! Smooth multipliers from a translation matrix element, without sigma-finiteness of the resolution. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Multi
open Profile Tube
open Modulation (Test hat)
open Insertion (Bump)
open TensorWightman.QFT.Wightman.System renaming smooth → smoothInsertion
open Diagonal
variable {X : Type} [MeasurableSpace X] {μ : Measure X}

lemma weighted_average {p : X → Four} (hp : Measurable p)
    {w : X → ℂ} (hm : Measurable w) (hi : Integrable w μ) (g : Test) :
    (∫ x, g (p x) * w x ∂μ) =
    ∫ a : H4, hat g a * ∫ x, character (dual a) (p x) * w x ∂μ := by
  let f (x : X) := ‖w x‖.toNNReal
  let ν := μ.withDensity (fun x => (f x : ℝ≥0∞))
  let z (x : X) := w x / (‖w x‖ : ℂ)
  have hf : Measurable f := hm.norm.real_toNNReal
  have hz : Measurable z := hm.div (Complex.continuous_ofReal.measurable.comp hm.norm)
  have : IsFiniteMeasure ν := by
    constructor
    rw [show ν = μ.withDensity (fun x => ENNReal.ofReal ‖w x‖) from rfl,
      withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi.norm (ae_of_all _ fun _ => norm_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hi' : Integrable z ν := by
    apply (integrable_const (μ := ν) (1 : ℝ)).mono' hz.aestronglyMeasurable
    filter_upwards with x
    simp only [z,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_norm]
    by_cases he : ‖w x‖ = 0
    · simp [he]
    · exact (div_self he).le
  have hs (x : X) : (f x : ℂ) * z x = w x := by
    simp only [f,z,Real.coe_toNNReal _ (norm_nonneg _)]
    by_cases hw : w x = 0
    · simp [hw]
    rw [mul_div_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr hw)]
  have he (k : Four → ℂ) : (∫ x, k (p x) * z x ∂ν) = ∫ x, k (p x) * w x ∂μ := by
    rw [show ν = μ.withDensity (fun x => (f x : ℝ≥0∞)) from rfl,
      integral_withDensity_eq_integral_smul₀ hf.aemeasurable]
    apply integral_congr_ae
    filter_upwards with x
    rw [NNReal.smul_def,← Complex.coe_smul,smul_eq_mul,mul_left_comm]
    exact congrArg (k (p x) * ·) (hs x)
  rw [← he g,TensorWightman.QFT.PVM.Family.averaged hp hz hi']
  exact integral_congr_ae (ae_of_all _ fun a => congrArg (hat g a * ·)
    (he (character (dual a))))

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : Action E} {R : Resolution E}

theorem matrix_formula (hd : Diagonalizes A R) (hm : ∀ v, Measurable (R.ψ v))
    (u v : E) (h : Bump) :
    Insertion.matrix R u v h = ∫ a : H4, hat (smoothInsertion h) a * ⟪u,A.T (dual a) v⟫_ℂ := by
  let w (x : R.X) := ⟪R.ψ u x,R.ψ v x⟫_ℂ
  have hw : Measurable w := (show Continuous (fun p : ℂ × ℂ => ⟪p.1,p.2⟫_ℂ) from
    continuous_fst.inner continuous_snd).measurable.comp ((hm u).prodMk (hm v))
  have hi : Integrable w R.μ := by
    apply ((R.square u).add (R.square v)).mono' hw.aestronglyMeasurable
    filter_upwards with x
    refine (norm_inner_le_norm _ _).trans ?_
    change _ ≤ ‖R.ψ u x‖ ^ 2 + ‖R.ψ v x‖ ^ 2
    nlinarith [sq_nonneg (‖R.ψ u x‖ - ‖R.ψ v x‖)]
  have hs (q : Four) : ⟪u,A.T q v⟫_ℂ =
      ∫ x, character q (R.momentum x) * w x ∂R.μ := by
    rw [R.pair]
    apply integral_congr_ae
    filter_upwards [hd q v] with x hx
    rw [hx,← smul_eq_mul,inner_smul_right]
  simp_rw [hs]
  rw [← weighted_average (meas_momentum R) hw hi,Insertion.matrix]
  apply integral_congr_ae
  filter_upwards with x
  rw [Complex.real_smul,← smul_eq_mul,inner_smul_right]
  rfl

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

def phaseAt (ρ : P →L[ℝ] Four) : H4 →L[ℝ] Residual.Form P :=
  LinearMap.toContinuousLinearMap {
    toFun := fun a => (Residual.waves coords a).comp ρ
    map_add' := by intro a b; rw [map_add]; rfl
    map_smul' := by intro r a; rw [_root_.map_smul]; rfl }

lemma phase_pure (ρ : P →L[ℝ] Four) : Modulation.Pure (phaseAt ρ) :=
  fun a p => Residual.waves_re coords a (ρ p)

def oscillate (ρ : P →L[ℝ] Four) (F : SchwartzMap P ℂ) (a : H4) :=
  Modulation.shift (K := phaseAt ρ) (phase_pure ρ) F a

lemma oscillate_apply (ρ : P →L[ℝ] Four) (F : SchwartzMap P ℂ) (a : H4) (p : P) :
    oscillate ρ F a p = character (dual a) (ρ p) * F p := by
  rw [← phase]
  rfl

theorem filter_matrix (hd : Diagonalizes A R) (hm : ∀ v, Measurable (R.ψ v))
    (ρ : P →L[ℝ] Four) (F : SchwartzMap P ℂ) (T : SchwartzMap P ℂ →L[ℂ] ℂ)
    {u v : E} (ht : ∀ a, T (oscillate ρ F a) = ⟪u,A.T (dual a) v⟫_ℂ) (h : Bump) :
    T (h.apply ρ F) = Insertion.matrix R u v h := by
  let g := smoothInsertion h
  have he : (Modulation.summable (K := phaseAt ρ) (phase_pure ρ) (hat g) F volume).test =
      h.apply ρ F := by
    apply SchwartzMap.ext
    intro p
    change (∫ a : H4, (hat g a • oscillate ρ F a) p) = _
    rw [Bump.apply_eq,Complex.real_smul]
    change _ = g (ρ p) * F p
    rw [← Modulation.inversion g (ρ p),← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with a
    rw [smul_apply,oscillate_apply,smul_eq_mul,mul_assoc,mul_left_comm]
  rw [← he,SchwartzIntegral.interchange,matrix_formula hd hm]
  apply integral_congr_ae
  filter_upwards with a
  rw [_root_.map_smul,smul_eq_mul]
  exact congrArg (hat g a * ·) (ht a)

end SpinGap.Pilot.Multi
