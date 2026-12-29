module

public import PilotRealBoost

@[expose] public section

/-! Invariance of the actual spin-two measure. Compare the same
mixed shear in two frames and cancel its strictly positive weight on
the timelike region. No finiteness of the entire measure is required. -/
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
open Full (back)

def key (q : Four) := ENNReal.ofReal (coeff q (leg q) axis2)
lemma key_meas : Measurable key := (coeff_meas leg_cont axis2).ennreal_ofReal

lemma mass_inv (b : Space3) (q : Four) : mass (boost b q) = mass q := isometry b _ _
lemma pi_inv (b : Space3) (q a c : Four) :
    pi (boost b q) (boost b a) (boost b c) = pi q a c := by
  rw [pi_eq,pi_eq,mass_inv,isometry,isometry,isometry]

lemma coeff_inv (b : Space3) (q a c : Four) :
    coeff (boost b q) (boost b a) (boost b c) = coeff q a c := by
  rw [coeff_eq,coeff_eq,pi_inv,pi_inv,pi_inv]

def test (b : Space3) (q : Four) := boost (-b) (leg (boost b q))
def second (b : Space3) := boost (-b) axis2
lemma test_cont (b : Space3) : Continuous (test b) :=
  (continuous_boost _).comp (leg_cont.comp (continuous_boost _))
lemma test_pi (b : Space3) (q : Four) : pi q (test b q) (second b) = 0 := by
  rw [← pi_inv b,test,second,back,back,pi_shear]
lemma test_coeff (b : Space3) (q : Four) :
    ENNReal.ofReal (coeff q (test b q) (second b)) = key (boost b q) := by
  rw [← coeff_inv b,test,second,back,back]
  rfl

def raise (a : Mom) : Four := (a 0,-a 1,-a 2,-a 3)
lemma raise_cont : Continuous raise := by unfold raise; fun_prop
lemma raise_lower (q : Four) : raise (KL.lower q) = q := by simp [raise,KL.lower]
lemma entry_cont : Continuous entry :=
  (PiLp.continuous_ofLp 2 _).comp coords.continuous

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {A : Resolution E}
  {t : A.X → Lie.Tensor} {ρ σ : Measure Four} {S : Set Four}

lemma mixed (L : KL.Law A ρ σ) (h : Reads A t)
    {r : Four → Four} (hr : Continuous r) (c : Four)
    (ht : ∀ q, pi q (r q) c = 0) (hS : MeasurableSet S) :
    (∫⁻ x in A.momentum ⁻¹' (S ∩ band), ENNReal.ofReal
      (‖t x (r (A.momentum x)) c‖^2) ∂A.μ) =
    ∫⁻ q in S, ENNReal.ofReal (coeff q (r q) c) ∂σ := by
  have hd := L.diagonal (fun a => entry (r (raise a)))
    (entry_cont.comp (hr.comp raise_cont)) (entry c) S hS
  have hset : A.momentum ⁻¹' band = {x | 0 < Polarization.mass2 (A.p x)} := by
    ext x
    simp only [mem_preimage,band,mem_ofPred_eq,mass_eq,KL.lower_at]
  have he (x : A.X) : raise (A.p x) = A.momentum x := by
    rw [← KL.lower_at,raise_lower]
  have h0 (q : Four) : KL.proj (KL.lower q) (entry (r q)) (entry c) = 0 := ht _
  simp only [KL.strength,he,raise_lower,h0,zero_pow (by decide : (2 : ℕ) ≠ 0),ENNReal.ofReal_zero,lintegral_zero,zero_add] at hd
  simp only [preimage_inter,hset,h _ _ _,coeff]
  exact hd

lemma band_pre (b : Space3) : boost b ⁻¹' band = band := by
  ext q
  simp only [band,mem_preimage,mem_ofPred_eq,mass_inv]

lemma transported (L : KL.Law A ρ σ) (h : Reads A t)
    {b : Space3} (hb : Carries A.μ A.momentum t b) :
    (σ.map (boost b)).withDensity key = σ.withDensity key := by
  apply Measure.ext
  intro S hS
  have hm := (continuous_boost b).measurable
  rw [withDensity_apply _ hS,withDensity_apply _ hS,setLIntegral_map hS key_meas hm]
  have hl := mixed L h (test_cont b) (second b) (test_pi b) (hm hS)
  simp only [test_coeff] at hl
  have hr := mixed L h leg_cont axis2 pi_shear hS
  have he := hb.diagonal (KL.joint_meas A) leg_cont axis2 (hS.inter band_meas)
  rw [preimage_comp,preimage_inter,band_pre] at he
  exact hl.symm.trans (he.trans hr)

lemma cancel (hp : ∀ᵐ q ∂σ, 0 < mass q) :
    (σ.withDensity key).withDensity (fun q => (key q)⁻¹) = σ := by
  rw [← withDensity_mul _ key_meas key_meas.fun_inv]
  refine (withDensity_congr_ae ?_).trans withDensity_one
  filter_upwards [hp] with q hq
  exact ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (coeff_shear hq)).ne'
    ENNReal.ofReal_ne_top

theorem invariant (L : KL.Law A ρ σ) (h : Reads A t)
    {b : Space3} (hb : Carries A.μ A.momentum t b) :
    σ.map (boost b) = σ := by
  have hp : ∀ᵐ q ∂σ, 0 < mass q := by simp_rw [mass_eq]; exact L.timelike
  have hp' : ∀ᵐ q ∂σ.map (boost b), 0 < mass q := by
    rw [ae_map_iff (continuous_boost b).measurable.aemeasurable band_meas]
    simpa only [mass_inv] using! hp
  calc
    _ = _ := (cancel hp').symm
    _ = _ := by rw [transported L h hb,cancel hp]

theorem covariant (L : KL.Law A ρ σ) (h : Reads A t)
    (hb : ∀ b, Carries A.μ A.momentum t b) : KL.Covariant σ := by
  intro r hr u
  let b := r⁻¹ • u
  refine ⟨⟨boost b,continuous_boost b⟩,row hr u,fun S hS => ?_⟩
  change σ (boost b ⁻¹' S) = _
  rw [← Measure.map_apply (continuous_boost _).measurable hS.measurableSet,invariant L h (hb b)]

end SpinGap.Pilot.Mass

namespace SpinGap.Pilot.Full
open Null Profile
open Stress (System rank label)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {s : Spectral E} (O : System s)
    (h : O.Tensorial) (hs : Stress.symmetric O) (hc : Stress.conserved O)

include h hs hc in
theorem invariant (b : Space3) : (sigma O).map (boost b) = sigma O := by
  apply Mass.invariant (law O h hs hc) (reads O h hs hc)
  rw [momentum O h hs hc]
  exact carries O h b

include h hs hc in
theorem spin_covariant : KL.Covariant (sigma O) := by
  apply Mass.covariant (law O h hs hc) (reads O h hs hc)
  rw [momentum O h hs hc]
  exact carries O h

end SpinGap.Pilot.Full
