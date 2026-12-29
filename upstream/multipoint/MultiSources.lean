module

public import MultiClosed

@[expose] public section

/-! The spatially quantized right vectors with the original compact time window. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Wightman.StressTensor
open Profile Tube
open Multi
open Fields (Args turn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : Wightman.System d L} {n : ℕ}
    (A : StressTensor W)

open Operator
open Flux (Ix)
open Null (U V entry)
open TensorWightman.QFT.Wightman.Multiplet (multiplier)

open Modes
open Diagonal
variable (D : Direction) (i j k : Ix)

lemma curl_time (hw : W.Fixed) {q : Four} (hq : 0 < q.1)
    {s : ℝ} (hs : 0 ≤ s) :
    A.curlState D (q + (s,0)) i j k = A.input.R.U 0 s (A.curlState D q i j k) := by
  rw [A.curl_shift hw D i j k hq hs,show ((0,0) : Four) = 0 from rfl,d.spectral.A.at_zero]

lemma curl_space (hw : W.Fixed) {q : Four} (hq : 0 < q.1) (b : Space3) :
    A.curlState D (q + (0,b)) i j k = d.spectral.A.T (0,b) (A.curlState D q i j k) := by
  rw [A.curl_shift hw D i j k hq le_rfl,A.input.R.init le_rfl]
  rfl

def tangent (D : Direction) (y : Plane) (τ : ℝ) :=
  foot D y + (-τ) • (normal D).e

lemma tangent_cont (D : Direction) (y : Plane) : Continuous (tangent D y) := by
  unfold tangent
  fun_prop

lemma curl_parallel (hw : W.Fixed) (b : Space3) :
    A.input.R.Shift b (A.curlState D (1,0) i j k) (A.curlState D (1,b) i j k) := by
  have h := A.curl_space D i j k hw (q := (1,0)) zero_lt_one b
  rw [Prod.mk_add_mk,add_zero,zero_add] at h
  rw [h]
  exact System.shift_vector _ _ _

lemma curl_cont (hw : W.Fixed) (y : Plane) :
    Continuous (fun τ => A.curlState D (1,tangent D y τ) i j k) := by
  let b : C(Plane,Space3) := ⟨_,(tangent_cont D y).comp continuous_fst⟩
  have h := Resolution.cont_shift (A := A.input.R) (b := b) (V := fun z =>
    A.curlState D (1,tangent D y z.1) i j k) (fun z => A.curl_parallel D i j k hw (b z))
  have hf : Continuous (fun τ : ℝ => (τ,(0:ℝ))) := continuous_id.prodMk continuous_const
  have he := h.comp hf
  exact he

abbrev Band := Operator.Interval (1/2)
abbrev bandMeasure := Operator.lengthMeasure (1/2)

def integrand (y : Plane) (τ : Band) :=
  (-Complex.I * (Flux.Window.η τ : ℂ)) • A.curlState D (1,tangent D y τ) i j k

def sourceVector (y : Plane) := ∫ τ, A.integrand D i j k y τ ∂bandMeasure

lemma integrand_cont (hw : W.Fixed) (y : Plane) : Continuous (A.integrand D i j k y) :=
  (continuous_const.mul (Complex.continuous_ofReal.comp
    (Flux.Window.η_smooth.continuous.comp continuous_subtype_val))).smul
      ((A.curl_cont D i j k hw y).comp continuous_subtype_val)

lemma source_created (hw : W.Fixed) (y : Plane) :
    A.input.R.Created (A.sourceVector D i j k y) :=
  A.integrate_created bandMeasure (A.integrand_cont D i j k hw y)
    (fun _ => A.created_smul (A.curl_created _ _ _ _ _) _)

lemma tangent_add (y : Plane) (τ : ℝ) :
    (1,tangent D 0 τ) + ((0,foot D y) : Four) = (1,tangent D y τ) := by
  rw [Prod.mk_add_mk,add_zero,tangent,tangent,foot_zero,zero_add,add_comm]

lemma source_space (hw : W.Fixed) (y : Plane) :
    A.sourceVector D i j k y =
    d.spectral.A.T (0,foot D y) (A.sourceVector D i j k 0) := by
  unfold sourceVector
  rw [← (d.spectral.A.T (0,foot D y)).integral_comp_comm
    (compact_int bandMeasure (A.integrand_cont _ _ _ _ hw 0))]
  apply integral_congr_ae
  filter_upwards with τ
  rw [integrand,integrand,_root_.map_smul,← tangent_add]
  exact congrArg (fun u => (-Complex.I * (Flux.Window.η τ : ℂ)) • u)
    (A.curl_space D i j k hw (q := (1,tangent D 0 τ)) zero_lt_one _)

lemma source_parallel (hw : W.Fixed) :
    ∃ b : C(Plane,Space3), ∀ y, A.input.R.Shift (b y)
      (A.sourceVector D i j k 0) (A.sourceVector D i j k y) := by
  refine ⟨⟨_,foot_cont D⟩,fun y => ?_⟩
  rw [A.source_space D i j k hw y]
  exact System.shift_vector _ _ _

lemma band_integral (f : ℝ → ℂ) :
    (∫ τ : Band, (Flux.Window.η τ : ℂ) * f τ ∂bandMeasure) =
      ∫ τ : ℝ, (Flux.Window.η τ : ℂ) * f τ := by
  rw [bandMeasure,lengthMeasure,integral_subtype_comap measurableSet_Icc
    (fun τ : ℝ => (Flux.Window.η τ : ℂ) * f τ)]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro τ hτ
  have he : Flux.Window.η τ = 0 := by
    by_contra h
    exact hτ (abs_le.mp (by simpa only [Real.norm_eq_abs] using! Flux.Window.η_support h))
  rw [he,Complex.ofReal_zero,zero_mul]

lemma curl_displaced (hw : W.Fixed) {t : ℝ} (ht : 0 ≤ t) (b : Space3) :
    A.curlState D (1+t,b) i j k =
      A.input.R.U 0 t (A.curlState D (1,b) i j k) := by
  have h := A.curl_time D i j k hw (q := (1,b)) zero_lt_one ht
  rwa [Prod.mk_add_mk,add_zero] at h

/-- Exact time weight and insertion phase in the spatial reading. -/
theorem source_read (hw : W.Fixed) {t : ℝ} (ht : 0 ≤ t)
    (y : Plane) (w : E) (f : ℝ → ℂ)
    (he : ∀ τ, f τ = ⟪w,A.curlState D (1+t,tangent D y τ) i j k⟫_ℂ) :
    -Complex.I * (∫ τ : ℝ, (Flux.Window.η τ : ℂ) * f τ) =
      ⟪w,A.input.R.U 0 t (A.sourceVector D i j k y)⟫_ℂ := by
  have h := compact_int bandMeasure (A.integrand_cont D i j k hw y)
  let U := A.input.R.U 0 t
  have hk := compact_int bandMeasure (U.continuous.comp (A.integrand_cont D i j k hw y))
  rw [← band_integral,← integral_const_mul,sourceVector,← U.integral_comp_comm h]
  have hl := integral_inner (𝕜 := ℂ) hk w
  simp only [comp_apply] at hl
  rw [← hl]
  apply integral_congr_ae
  filter_upwards with τ
  rw [he,A.curl_displaced D i j k hw ht,integrand,_root_.map_smul,
    inner_smul_right,mul_assoc]

end SpinGap.Pilot.Wightman.StressTensor
