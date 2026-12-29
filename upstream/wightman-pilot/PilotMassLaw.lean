module

public import PilotMassDiagonal

@[expose] public section

/-! Recover the conventional Källén–Lehmann coefficients as measures
on timelike four-momenta in the normalization of the published theorem. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Mass
open Profile Lie
open Flux (Ix)
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {p : Y → Four}
    {T : Y → Lie.Tensor} {f : Four → ℝ}

open Null (U entry)
open Diagonal

def band := {q : Four | 0 < mass q}
lemma band_meas : MeasurableSet band := measurableSet_lt measurable_const smooth_mass.continuous.measurable

def positive (μ : Measure Y) (p : Y → Four) (w : Y → ℝ) :=
  weighted (μ.restrict (p ⁻¹' band)) p w

variable {w z : Y → ℝ} {B : Set Four}

lemma positive_in (hp : Measurable p) (w : Y → ℝ) :
    ∀ᵐ q ∂positive μ p w, 0 < Polarization.mass2 (KL.lower q) := by
  simp_rw [← mass_eq]
  rw [ae_iff]
  change positive μ p w bandᶜ = 0
  rw [positive,weighted_apply hp band_meas.compl,Measure.restrict_restrict (hp band_meas.compl),
    preimage_compl,compl_inter_self,Measure.restrict_empty,lintegral_zero_measure]

lemma positive_apply (hp : Measurable p) (hB : MeasurableSet B)
    (hw : Measurable w) {k : Four → ℝ} (hk : Measurable k) :
    (∫⁻ q in B, ENNReal.ofReal (k q) ∂positive μ p w) =
      ∫⁻ x in p ⁻¹' (B ∩ band), ENNReal.ofReal (w x) * ENNReal.ofReal (k (p x)) ∂μ := by
  rw [positive,weighted,setLIntegral_map hB hk.ennreal_ofReal hp,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hw.ennreal_ofReal
      (g := fun x => ENNReal.ofReal (k (p x))) (hk.ennreal_ofReal.comp hp) (hp hB),
    Measure.restrict_restrict (hp hB),preimage_inter]
  rfl

def rho (μ : Measure Y) (p : Y → Four) (T : Y → Lie.Tensor) := positive μ p (fun x => scalar (T x))
def sigma (μ : Measure Y) (p : Y → Four) (T : Y → Lie.Tensor) :=
  positive μ p (fun x => spin (p x) (T x))

lemma scalar_nonneg (t : Lie.Tensor) : 0 ≤ scalar t := by unfold scalar; positivity
lemma spin_nonneg {q : Four} (h : 0 < mass q) (t : Lie.Tensor) : 0 ≤ spin q t :=
  div_nonneg (sq_nonneg _) (coeff_shear h).le
lemma prediction_nonneg {q : Four} (h : 0 < mass q) (t : Lie.Tensor) (a b : Four) :
    0 ≤ prediction q t a b :=
  add_nonneg (mul_nonneg (sq_nonneg _) (scalar_nonneg _))
    (mul_nonneg (coeff_nonneg h _ _) (spin_nonneg h _))

lemma Fixed.identity (h : Fixed μ p T) (ht : ∀ᵐ x ∂μ, transverse (p x) (T x))
    (hp : Measurable p) (hρ : Measurable fun x => scalar (T x))
    (hσ : Measurable fun x => spin (p x) (T x))
    {r : Four → Four} (hr : Continuous r) (b : Four)
    (hm : Measurable fun x => T x (r (p x)) b) (hB : MeasurableSet B) :
    (∫⁻ x in p ⁻¹' (B ∩ band), ENNReal.ofReal (‖T x (r (p x)) b‖^2) ∂μ) =
      (∫⁻ q in B, ENNReal.ofReal ((pi q (r q) b)^2) ∂rho μ p T) +
      (∫⁻ q in B, ENNReal.ofReal (coeff q (r q) b) ∂sigma μ p T) := by
  have hk : Measurable (fun q => (pi q (r q) b)^2) :=
    (pi_meas hr continuous_const).pow_const 2
  have hl := coeff_meas hr b
  have hz : Measurable (fun x => Mass.prediction (p x) (T x) (r (p x)) b) :=
    ((hk.comp hp).mul hρ).add ((hl.comp hp).mul hσ)
  have hC := hB.inter band_meas
  rw [positive_eq hp hC factor_cont.measurable (fun _ hq => factor_pos hq.2)
    (hm.norm.pow_const 2) hz (fun _ _ => sq_nonneg _) (fun _ hx => prediction_nonneg hx.2 _ _ _)
    (h.prediction ht hp hr b),rho,sigma,positive_apply hp hB hρ hk,positive_apply hp hB hσ hl]
  rw [← lintegral_add_left (f := fun x =>
      ENNReal.ofReal (scalar (T x)) * ENNReal.ofReal (pi (p x) (r (p x)) b ^ 2))
    (hρ.ennreal_ofReal.mul (hk.ennreal_ofReal.comp hp))]
  apply setLIntegral_congr_fun (hp hC)
  intro x hx
  dsimp only
  have hx' : 0 < mass (p x) := hx.2
  rw [Mass.prediction,ENNReal.ofReal_add
    (mul_nonneg (sq_nonneg _) (scalar_nonneg _))
    (mul_nonneg (coeff_nonneg hx' _ _) (spin_nonneg hx' _)),
    ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_mul (coeff_nonneg hx' _ _)]
  simp only [mul_comm]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {A : Resolution E}

def Reads (A : Resolution E) (T : A.X → Lie.Tensor) :=
  ∀ x u v, T x u v = KL.read (A.t x) (entry u) (entry v)

lemma Reads.application {T : A.X → Lie.Tensor} (h : Reads A T)
    {a : Mom → Mom} (ha : Continuous a) (b : Mom) :
    Measurable (fun x => T x (vec (a (KL.lower (A.momentum x)))) (vec b)) := by
  simp_rw [h _ _ _,entry_vec,KL.lower_at]
  exact KL.read_meas ha b

lemma Reads.scalar_meas {T : A.X → Lie.Tensor} (h : Reads A T) :
    Measurable (fun x => scalar (T x)) := by
  have ht : Measurable (fun x => trace (T x)) := by
    apply Finset.measurable_sum
    intro i _
    apply Measurable.fun_smul measurable_const
    simp_rw [h _ _ _]
    exact KL.read_meas (A := A) (a := fun _ => entry (U i)) continuous_const _
  exact (ht.norm.pow_const 2).div_const 9

lemma Reads.spin_meas {T : A.X → Lie.Tensor} (h : Reads A T) :
    Measurable (fun x => spin (A.momentum x) (T x)) := by
  exact ((h.application (KL.leg_cont 1) (KL.unit 2)).norm.pow_const 2).div
    ((coeff_meas leg_cont axis2).comp (KL.joint_meas A))

/-- No KL law is among the hypotheses. The weak Lorentz action and the
two algebraic identities on the original vector amplitudes suffice. -/
theorem law {T : A.X → Lie.Tensor} (h : Reads A T)
    (hl : Lie.LocallyFinite A.μ A.momentum T) (hc : Lie.Covariant A.μ A.momentum T)
    (ht : ∀ᵐ x ∂A.μ, transverse (A.momentum x) (T x)) :
    KL.Law A (rho A.μ A.momentum T) (sigma A.μ A.momentum T) := by
  have hp := KL.joint_meas A
  have he := fixed (hl.regular hp) (infinitesimal hp hl hc) ht
  refine ⟨positive_in hp _,?_⟩
  intro a ha b B hB
  have e := he.identity ht hp h.scalar_meas h.spin_meas
    (r := fun q => vec (a (KL.lower q)))
    (cont_vec.comp (ha.comp KL.lower_continuous)) (vec b) (h.application ha b) hB
  simp only [h _ _ _,pi,coeff,entry_vec,KL.lower_at,preimage_inter] at e
  have hset : A.momentum ⁻¹' band = {x | 0 < Polarization.mass2 (A.p x)} := by
    ext x
    simp only [mem_preimage,band,mem_ofPred_eq,mass_eq,KL.lower_at]
  rw [hset] at e
  exact e

end SpinGap.Pilot.Mass
