module

public import MultiSpatial

@[expose] public section

/-! Transformation of the pointwise Euclidean curl when the whole experiment is turned first. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Multi
open Profile Tube
open Operator
open Flux (Ix)
open Null (U V entry)
open TensorWightman.QFT.Wightman.Multiplet (multiplier)

def eps (D : Direction) (i : Ix) : ℂ := parity D i
def eps3 (D : Direction) (i j k : Ix) := eps D i * eps D j * eps D k

def turnJet (D : Direction) (f : Jet ℂ) : Jet ℂ :=
  fun i j k => eps3 D i j k * f (exchange D i) (exchange D j) (exchange D k)

lemma eps_sq (D : Direction) (i : Ix) : eps D i * eps D i = 1 := by
  rw [eps,← pow_two,← Complex.ofReal_pow,parity_sq,Complex.ofReal_one]

lemma turn_trace (D : Direction) (f : Jet ℂ) (i j k : Ix) :
    diagonalPart (turnJet D f) i j k =
      eps3 D i j k * diagonalPart f (exchange D i) (exchange D j) (exchange D k) := by
  by_cases h : j = k
  · subst k
    rw [diagonalPart,diagonalPart,ite_eq_left rfl,ite_eq_left rfl,
      ← Equiv.sum_comp (exchange D) (fun a => f (exchange D i) a a),Finset.mul_sum]
    simp only [turnJet,eps3,mul_assoc (eps D i),eps_sq]
  simp only [diagonalPart,ite_eq_right h,ite_eq_right ((exchange D).injective.ne h),mul_zero]

lemma turn_adjust (D : Direction) (f : Jet ℂ) (i j k : Ix) :
    adjust (turnJet D f) i j k =
      eps3 D i j k * adjust f (exchange D i) (exchange D j) (exchange D k) := by
  simp only [adjust,turn_trace,turnJet,eps3,smul_eq_mul]
  ring

lemma turn_pair (a : Axis) (x y : Four) :
    Corr.toTime a (Null.pair x y) = Null.pair (Corr.quarter a x) (Corr.quarter a y) := by
  refine Sigma.ext ?_ ?_
  · rfl
  apply heq_of_eq
  funext k
  fin_cases k
  · exact turn_vector a x
  · exact turn_vector a y

lemma curl_reframe (D : Direction) (P Q : Ix → Ix → Four → ℂ) {q : Four}
    (h : ∀ j k, DifferentiableAt ℝ (Q j k) (Corr.quarter (normal D) q))
    (he : ∀ j k, P j k =ᶠ[𝓝 q] fun x =>
      (eps D j * eps D k) * Q (exchange D j) (exchange D k) (Corr.quarter (normal D) x))
    (a b c : Ix) :
    stressCurl P a b c q =
      eps3 D a b c * stressCurl Q (exchange D a) (exchange D b) (exchange D c)
        (Corr.quarter (normal D) q) := by
  let B := Pair.rotate (normal D) (π/2)
  rw [stressCurl,stressCurl,← turn_adjust]
  apply congrArg (fun f => adjust f a b c)
  funext i j k
  let g := Q (exchange D j) (exchange D k)
  have hg : DifferentiableAt ℝ g (B q) := h _ _
  have hc := hg.hasFDerivAt.comp q B.hasFDerivAt
  change fderiv ℝ (P j k) q (Flux.axis i) =
    eps3 D i j k * fderiv ℝ g (B q) (Flux.axis (exchange D i))
  rw [(he j k).fderiv_eq,axis_U,axis_U]
  change fderiv ℝ (fun y => (eps D j * eps D k) * (g ∘ B) y) q _ = _
  rw [fderiv_const_mul hc.differentiableAt,hc.fderiv,smul_apply,
    ContinuousLinearMap.comp_apply,show B (U i) = _ from quarter_frame D i,
    _root_.map_smul,Complex.real_smul,smul_eq_mul,eps3]
  have algebra (a b c d : ℂ) : b * c * (a * d) = a * b * c * d := by ring
  exact algebra _ _ _ _

end SpinGap.Pilot.Multi

namespace SpinGap.Pilot.Wightman.StressTensor
open TensorWightman.QFT.Wightman.System (vec)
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
open TensorWightman.QFT.Wightman.Multiplet (label multiplier wick_weight)
open TensorWightman.QFT.Wightman.Multiplet renaming phase → tensorPhase

lemma scale_pair (x y : Four) (t u : ℝ) :
    A.multiplet.label (Null.pair (t • x) (u • y)) =
      (↑t * ↑u : ℂ) • A.multiplet.label (Null.pair x y) := by
  unfold label contract
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _
  change Null.Choices at p
  erw [wick_weight,wick_weight,Null.pair_weight,Null.pair_weight,
    Null.entry_smul,Null.entry_smul,smul_smul]
  have algebra (δ : ℂ) (w z : ℝ) :
      δ * ↑(t*w*(u*z)) = (↑t * ↑u) * (δ * ↑(w*z)) := by push_cast; ring
  exact congrArg (fun z : ℂ => z • A.name (Null.idx p))
    (algebra (tensorPhase (Null.idx p)) (Null.entry x (p 0)) (Null.entry y (p 1)))

lemma double_label (D B : Direction) (i j : Ix) :
    A.multiplet.label (Corr.toTime (normal D) (Corr.toTime (normal B) (stressArg i j))) =
      (eps B i * eps B j) •
        A.multiplet.label (Corr.toTime (normal D) (stressArg (exchange B i) (exchange B j))) := by
  unfold stressArg
  rw [turn_pair,turn_pair,turn_pair,quarter_frame,quarter_frame,Corr.quarter,
    _root_.map_smul,_root_.map_smul]
  exact A.scale_pair _ _ _ _

lemma state_reframe (D B : Direction) (i j : Ix) (q : Four) :
    A.state (Corr.toTime (normal D) (Corr.toTime (normal B) (stressArg i j))) q =
      (eps B i * eps B j) •
        A.state (Corr.toTime (normal D) (stressArg (exchange B i) (exchange B j))) q := by
  rw [state,state,A.double_label,W.one,W.one,vec,vec]
  simp only [_root_.map_smul,LinearMap.smul_apply,Submodule.coe_smul_of_tower]

end SpinGap.Pilot.Wightman.StressTensor
