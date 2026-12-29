module

public import PilotAdapter
public import PilotStress
public import TensorWightman.Tests

@[expose] public section

/-! A polynomially weighted square-integrability estimate for the
spectral amplitude of any continuous translation-covariant field vector.
The sole estimate uses a dyadically dilated fixed Schwartz test. -/

open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal
noncomputable section
namespace SpinGap.Pilot.Growth
open Profile SchwartzIntegral
open Modulation (Test)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {P : PVM E} {A : Action E}

export TensorWightman.QFT.Growth
  (shrink shrink_norm estimate inflate exists_cut radius radius_ge radius_pos)

omit [CompleteSpace E] in
lemma polynomial (D : Test →L[ℂ] E) (f : Test) :
    ∃ (K : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ {r : ℝ} (hr : 1 ≤ r), ‖D (inflate f hr)‖ ≤ C * r^K := by
  let p := (normSeminorm ℂ E).comp D.toLinearMap
  have hp : Continuous p := D.continuous.norm
  obtain ⟨s,C,_,hc⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℂ Four ℂ) p hp
  let K := s.sup (fun i => i.1)
  let q := s.sup (schwartzSeminormFamily ℂ Four ℂ)
  refine ⟨K,C * q f,mul_nonneg C.coe_nonneg (apply_nonneg _ _),?_⟩
  intro r hr
  apply (hc _).trans
  change (C : ℝ) * q (inflate f hr) ≤ _
  rw [mul_assoc, mul_comm (q f)]
  apply mul_le_mul_of_nonneg_left _ C.coe_nonneg
  apply Seminorm.finset_sup_apply_le (mul_nonneg (by positivity) (apply_nonneg _ _))
  intro i hi
  have hK : i.1 ≤ K := Finset.le_sup (f := fun i => i.1) hi
  apply SchwartzMap.seminorm_le_bound ℂ _ _ _ (mul_nonneg (by positivity) (apply_nonneg _ _))
  intro x
  exact (estimate f hr i.1 i.2 x).trans
    (mul_le_mul (pow_le_pow_right₀ hr hK)
      (Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ Four ℂ) hi) f) (apply_nonneg _ _) (by positivity))

variable (F : P.Family)

def shell (n : ℕ) := {x : F.X | (1 + ‖F.momentum x‖) ∈
  Ico ((2:ℝ)^n) (2^(n+1))}

lemma measurable_shell (n : ℕ) : MeasurableSet (shell F n) :=
  (measurable_const.add F.measurable.norm) measurableSet_Ico

lemma cover : ⋃ n, shell F n = univ := by
  apply Set.eq_univ_of_forall
  intro x
  exact mem_iUnion.mpr (exists_nat_pow_near
    (le_add_of_nonneg_right (norm_nonneg (F.momentum x))) (by norm_num : (1:ℝ) < 2))

lemma large (n : ℕ) (f : Test) (hf : ∀ x, ‖x‖ ≤ 2 → f x = 1)
    (x : F.X) (hx : x ∈ shell F n) :
    (inflate f (radius_ge n)) (F.momentum x) = 1 := by
  apply hf
  rw [shrink_norm (radius_ge n),inv_mul_le_iff₀ (radius_pos n)]
  have hy : 1 + ‖F.momentum x‖ < 2^(n+1) := hx.2
  unfold radius
  rw [pow_succ] at hy
  linarith

def weight (D : Test →L[ℂ] E) (k : ℕ) (x : F.X) :=
  ‖F.amplitude D x‖ ^ 2 / (1 + ‖F.momentum x‖)^k

lemma meas_weight (D : Test →L[ℂ] E) (k : ℕ) : Measurable (weight F D k) :=
  ((F.amplitude_meas D).norm.pow_const 2).div
    ((measurable_const.add F.measurable.norm).pow_const k)

lemma positive (D : Test →L[ℂ] E) (k : ℕ) (x : F.X) : 0 ≤ weight F D k x := by
  unfold weight
  positivity

omit [CompleteSpace E] [InnerProductSpace ℂ E] in
lemma bound {C : ℝ} (n K : ℕ) (v : E) (hv : ‖v‖ ≤ C * radius n ^ K) :
    (radius n ^ (2*K+1))⁻¹ * ‖v‖^2 ≤ C^2 * (1/2:ℝ)^n := by
  have h := pow_le_pow_left₀ (norm_nonneg _) hv 2
  apply (mul_le_mul_of_nonneg_left h
    (inv_nonneg.mpr (pow_nonneg (radius_pos n).le (2*K+1)))).trans
  rw [mul_pow,pow_succ, mul_comm 2 K,pow_mul,one_div,inv_pow]
  have hn := (radius_pos n).ne'
  apply le_of_eq
  change _ = C^2 * (radius n)⁻¹
  field_simp

variable {D : Test →L[ℂ] E}

/-- Total polynomial growth with no separability assumption and no
Källén-Lehmann input. The exponent need not be optimal. -/
theorem tempered (h : A.Represents P.μ) (hp : P.Positive) (hd : Intertwines A D) :
    ∃ k : ℕ, Integrable (weight F D k) F.measure := by
  obtain ⟨f,hf⟩ := exists_cut (Y := Four) 2
  obtain ⟨K,C,_,hc⟩ := polynomial D f
  let k := 2*K+1
  let v (n : ℕ) := D (inflate f (radius_ge n))
  let g (n : ℕ) (x : F.X) := (radius n ^ k)⁻¹ * ‖F.ψ (v n) x‖^2
  have hg (n : ℕ) : Integrable (g n) F.measure := (F.square _).const_mul _
  have hb (n : ℕ) : ∀ᵐ x ∂F.measure.restrict (shell F n), ‖weight F D k x‖ ≤ g n x := by
    filter_upwards [ae_restrict_mem (measurable_shell F n),
      ae_restrict_of_ae (F.value h hp hd (inflate f (radius_ge n)))] with x hx hy
    rw [large F n f hf x hx,one_mul] at hy
    rw [Real.norm_of_nonneg (positive F D k x),weight,div_eq_inv_mul]
    dsimp only [g,v]
    rw [hy]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (pow_pos (radius_pos n) k)
      (pow_le_pow_left₀ (radius_pos n).le hx.1 k)) (by positivity)
  have hi (n : ℕ) : IntegrableOn (weight F D k) (shell F n) F.measure :=
    (hg n).restrict.mono' (meas_weight F D k).aestronglyMeasurable (hb n)
  refine ⟨k,integrableOn_univ.mp ?_⟩
  rw [← cover F]
  apply integrableOn_iUnion_of_summable_integral_norm hi
  apply Summable.of_nonneg_of_le (fun i => integral_nonneg fun _ => norm_nonneg _)
    _ ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).mul_left (C^2))
  intro n
  apply (integral_mono_ae (hi n).norm (hg n).restrict (hb n)).trans
  have hh : 0 ≤ᶠ[ae F.measure] g n := by
    filter_upwards with x
    change 0 ≤ (radius n ^ k)⁻¹ * ‖F.ψ (v n) x‖^2
    exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (radius_pos n).le _)) (sq_nonneg _)
  apply (setIntegral_le_integral (hg n) hh).trans
  rw [show g n = (fun x => (radius n ^ k)⁻¹ * ‖F.ψ (v n) x‖^2) from rfl,
    integral_const_mul,F.norm]
  exact bound n K _ (hc (radius_ge n))

theorem stable {j k : ℕ} (h : Integrable (weight F D j) F.measure) (hjk : j ≤ k) :
    Integrable (weight F D k) F.measure := by
  apply h.mono' (meas_weight F D k).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (positive _ _ _ _)]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) hjk)

theorem mixed {G : Test →L[ℂ] E} (h : A.Represents P.μ) (hp : P.Positive)
    (hd : Intertwines A D) (hg : Intertwines A G) :
    ∃ k : ℕ, Integrable (fun x =>
      ‖⟪F.amplitude D x,F.amplitude G x⟫_ℂ‖ / (1 + ‖F.momentum x‖)^k) F.measure := by
  obtain ⟨i,hi⟩ := tempered F h hp hd
  obtain ⟨j,hj⟩ := tempered F h hp hg
  let k := max i j
  refine ⟨k,((stable F hi (le_max_left i j)).add (stable F hj (le_max_right i j))).mono' ?_ ?_⟩
  · have hm : Measurable fun x => ⟪F.amplitude D x,F.amplitude G x⟫_ℂ :=
      (continuous_fst.inner continuous_snd).measurable.comp
        ((F.amplitude_meas D).prodMk (F.amplitude_meas G))
    exact (hm.norm.div
      ((measurable_const.add F.measurable.norm).pow_const k)).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (pow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) _)),Pi.add_apply,weight,weight,← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (norm_inner_le_norm _ _).trans
    nlinarith [sq_nonneg (‖F.amplitude D x‖ - ‖F.amplitude G x‖),
      sq_nonneg ‖F.amplitude D x‖,sq_nonneg ‖F.amplitude G x‖]

end SpinGap.Pilot.Growth
