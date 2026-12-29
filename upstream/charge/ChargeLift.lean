module

public import ChargeLocal

@[expose] public section

/-! From local real tests in the common domain to a weak jump for
arbitrary strictly ordered external Euclidean gaps. -/
open MeasureTheory Set Filter Topology Function
open scoped Real InnerProductSpace
noncomputable section
namespace SpinGap.Pilot.ChargeBoundary
open TensorWightman.QFT.Wightman.System renaming scalar → wordScalar
open TensorWightman.QFT.Wightman.System renaming flip → flipTest, flip_flip → flipTest_involutive
open Profile Tube Lists Modulation Wightman Wightman.System
open TensorWightman.QFT.Wightman.System (distribution expected reset slice_eq zero_total)
open Corr (SpaceTest)
variable {n : ℕ}

def limitMap (i : Fin n) (before : Bool) (φ : SpaceTest) :
    RawTest n →L[ℂ] RawTest (n+1) where
  toFun := limitTest i before φ
  map_add' := by
    intro f g
    apply SchwartzMap.ext
    intro p
    simp only [limitTest,SchwartzMap.compCLMOfContinuousLinearEquiv_apply,comp_apply,
      test_apply,add_apply,add_mul]
  map_smul' := by
    intro a f
    apply SchwartzMap.ext
    intro p
    simp only [limitTest,SchwartzMap.compCLMOfContinuousLinearEquiv_apply,comp_apply,
      test_apply,smul_apply,RingHom.id_apply,smul_eq_mul,mul_assoc]
  cont := (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (extract i.succ)).continuous.comp
    (test_cont (offset i before) (sign before) (Tensor.transform false φ))

lemma real_of_frames (U V : Dist (n+1)) (W : Dist n) (i : Fin n) (φ : SpaceTest)
    (h : ∀ g : Fin n → Test,
      Complex.I * (U (limitTest i true φ (flipTest _ (frame i g))) -
        V (limitTest i false φ (flipTest _ (frame i g)))) =
        W (Joint.mult (realTime i) (flipTest _ (frame i g)))) :
    RealLaw U V W i φ := by
  let D : Dist n := Complex.I •
    (U.comp (limitMap i true φ) - V.comp (limitMap i false φ)) - W.comp (Joint.mult (realTime i))
  have expr (f : RawTest n) : D f = Complex.I *
      (U (limitTest i true φ f) - V (limitTest i false φ f)) - W (Joint.mult (realTime i) f) :=
    rfl
  have hz : D.comp (flipTest n) = 0 := by
    apply frame_zero i
    intro g
    rw [ContinuousLinearMap.comp_apply,expr,h g,sub_self]
  intro f
  have hf : D (flipTest n (flipTest n f)) = 0 :=
    congrArg (fun z : Dist n => z (flipTest n f)) hz
  rw [flipTest_involutive,expr] at hf
  exact sub_eq_zero.mp hf

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {L : Type} [AddCommGroup L] [Module ℂ L] {d : Last.Data E} {F : System d L}
  {T : L} {a : Fin n → L} {i : Fin n} {φ : SpaceTest}

lemma on_slice (hw : F.Fixed) (a : Fin n → L) (c : ℂ) (f g : RawTest n)
    (h : ∀ p, total p = 0 → c * f p = g p) :
    c * F.expected a f = F.expected a g := by
  rw [← smul_eq_mul,← _root_.map_smul]
  apply slice_eq hw
  intro p _
  exact Eventually.of_forall (fun q => h (reset q) (zero_total q))

lemma stress_pin (hw : F.Fixed) (a : Fin (n+1) → L) (i : Fin n) (before : Bool)
    (φ ψ : SpaceTest) (g : Fin n → Test) :
    g i 0 * F.expected a (elementary (productTests i before φ ψ g)) =
      F.expected a (multiply (slot i (!before)) ψ
        (flipTest _ (limitTest i before φ (flipTest _ (frame i g))))) :=
  on_slice hw a _ _ _ (charge_product i before φ ψ g)

lemma velocity_pin (hw : F.Fixed) (a : Fin n → L) (i : Fin n)
    (ψ : SpaceTest) (g : Fin n → Test) :
    g i 0 * F.expected a (elementary (velocity i ψ g)) =
      F.expected a (multiply i ψ
        (flipTest _ (Joint.mult (realTime i) (flipTest _ (frame i g))))) :=
  on_slice hw a _ _ _ (velocity_product i ψ g)

lemma scalar_eq (F : System d L) (a : Fin n → L) (f : RawTest n) :
    F.scalar a f = F.expected a (flipTest n f) := by
  simp only [wordScalar,expected,Cone.scalar,distribution,ContinuousLinearMap.comp_apply]

lemma lift_terms {x y z u v w c : ℂ} (hx : c * x = u) (hy : c * y = v) (hz : c * z = w)
    (he : Complex.I * (x - y) = z) : Complex.I * (u - v) = w := by
  rw [← hx,← hy,← hz,← mul_sub,mul_left_comm,he]

lemma lift_scalar {x y z : ℕ → ℂ} {X Y Z : ℂ}
    (hx : Tendsto x atTop (𝓝 X)) (hy : Tendsto y atTop (𝓝 Y)) (hz : Tendsto z atTop (𝓝 Z))
    (he : ∀ᶠ k in atTop, Complex.I * (x k - y k) = z k) : Complex.I * (X-Y) = Z :=
  tendsto_nhds_unique (((hx.sub hy).const_mul Complex.I).congr' he) hz

/-- The disappearing central smear leaves exactly one freely variable
external test. No point field or equal-time restriction is introduced. -/
theorem MatrixRule.lift (h : MatrixRule F T a i φ) (hw : F.Fixed) :
    RealLaw (F.scalar (prior a i T)) (F.scalar (later a i T)) (F.scalar a) i φ := by
  refine real_of_frames (F.scalar (prior a i T)) (F.scalar (later a i T)) (F.scalar a) i φ ?_
  intro g
  let f := flipTest _ (frame i g)
  have h₁ := multiply_limit (slot i (!true)) (F.expected (put i true T a))
    (flipTest _ (limitTest i true φ f))
  have h₂ := multiply_limit (slot i (!false)) (F.expected (put i false T a))
    (flipTest _ (limitTest i false φ f))
  have h₃ := multiply_limit i (F.expected a) (flipTest _ (Joint.mult (realTime i) f))
  have hp : prior a i T = put i true T a := rfl
  have hq : later a i T = put i false T a := rfl
  rw [hp,hq,scalar_eq,scalar_eq,scalar_eq]
  refine lift_scalar h₁ h₂ h₃ ?_
  filter_upwards [h.products g] with k hk
  exact lift_terms (stress_pin hw (put i true T a) i true φ (center k) g)
    (stress_pin hw (put i false T a) i false φ (center k) g)
    (velocity_pin hw a i (center k) g) hk

theorem MatrixRule.weak (h : MatrixRule F T a i φ) (hw : F.Fixed)
    {y : Points n} (hy : y ∈ positive n) :
    Tendsto (fun s => ∫ v, φ v *
      (reading (F.scalar (prior a i T)) i true (Cone.exponent n y) s v -
       reading (F.scalar (later a i T)) i false (Cone.exponent n y) s v)) (𝓝[>] 0)
      (𝓝 (-deriv (fun t : ℝ => value (F.scalar a) (y + t • direction i)) 0)) :=
  system_jump hw a i T φ (h.lift hw) hy

/-- A one-field real-time normalization in the original domain of the
system implies the four-dimensional smeared version of the weak jump. -/
theorem LocalRule.weak (h : LocalRule F T (a i) φ) (hw : F.Fixed)
    {y : Points n} (hy : y ∈ positive n) :
    Tendsto (fun s => ∫ v, φ v *
      (reading (F.scalar (prior a i T)) i true (Cone.exponent n y) s v -
       reading (F.scalar (later a i T)) i false (Cone.exponent n y) s v)) (𝓝[>] 0)
      (𝓝 (-deriv (fun t : ℝ => value (F.scalar a) (y + t • direction i)) 0)) :=
  MatrixRule.weak (LocalRule.matrix (a := a) (i := i) h) hw hy

end SpinGap.Pilot.ChargeBoundary
