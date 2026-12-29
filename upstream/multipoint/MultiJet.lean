module

public import MultiSymbol

@[expose] public section

/-! Weak derivatives of one-field vectors and their exact translations in the original representation. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Wightman.System
open TensorWightman.QFT.Wightman.System (prepend)
open TensorWightman.QFT.Wightman.System (smear)
open Profile Tube
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} (W : System d L)

open Multi
open Corr (oneTest onMom)
open Curl (dir form)

def oneField (i : L) (q : Four) := W.point (fun _ : Fin 1 => i) (Pair.single q)

def jet (i : L) (v q : Four) :=
  W.distribution (fun _ : Fin 1 => i) (Joint.mult (form v) (oneTest q))

lemma one_field_test (i : L) (f : RawTest 1) :
    W.distribution (fun _ : Fin 1 => i) f = W.vec i (smear (onMom f)) := by
  let j := fun _ : Fin 1 => i
  let g := fun _ : Fin 1 => onMom f
  refine (congrArg (W.momentum j) (first_join f)).trans ((W.on_elements j g).trans ?_)
  rw [W.cons,W.empty_letters]
  rfl

lemma jet_field (i : L) (v q : Four) :
    W.jet i v q = W.vec i (smear (onMom (Joint.mult (form v) (oneTest q)))) :=
  W.one_field_test i _

lemma weak_jet (C : E →L[ℂ] ℂ) (i : L) (v : Four) {q : Four} (hq : 0 < q.1) :
    dir v (C ∘ W.oneField i) q = C (W.jet i v q) :=
  Curl.derivative (C.comp (W.distribution (fun _ : Fin 1 => i))) v hq

lemma single_prepend (q : Four) : Pair.single q = prepend q (0 : Points 0) := by
  funext i
  rw [Subsingleton.elim i 0]
  rfl

variable {W} (A : StressTensor W)
theorem one_shift (hw : W.Fixed) (i : L) {q : Four} (hq : 0 < q.1)
    {s : ℝ} (hs : 0 ≤ s) (b : Space3) :
    W.oneField i (q + (s,b)) =
      A.input.R.U 0 s (d.spectral.A.T (0,b) (W.oneField i q)) := by
  simp only [oneField,single_prepend]
  exact System.shift hw _ hq (fun i => Fin.elim0 i) hs b

theorem jet_shift (hw : W.Fixed) (i : L) (v : Four) {q : Four} (hq : 0 < q.1)
    {s : ℝ} (hs : 0 ≤ s) (b : Space3) :
    W.jet i v (q + (s,b)) =
      A.input.R.U 0 s (d.spectral.A.T (0,b) (W.jet i v q)) := by
  let B := (A.input.R.U 0 s).comp (d.spectral.A.T (0,b))
  apply ext_inner_left ℂ
  intro w
  let C := innerSL ℂ w
  have h' : 0 < (q+(s,b)).1 := add_pos_of_pos_of_nonneg hq hs
  change C (W.jet _ _ _) = (C.comp B) (W.jet _ _ _)
  rw [← W.weak_jet C _ _ h',← W.weak_jet (C.comp B) _ _ hq]
  have ht : Tendsto (fun r : ℝ => q + r • v) (𝓝 0) (𝓝 q) := by
    simpa only [zero_smul,add_zero] using!
      (show Continuous (fun r : ℝ => q + r • v) by fun_prop).tendsto 0
  apply EventuallyEq.deriv_eq
  filter_upwards [ht.eventually (continuous_fst.continuousAt.eventually (lt_mem_nhds hq))] with r hr
  change C (W.oneField i (q+(s,b)+r • v)) = _
  rw [add_right_comm,one_shift A hw i hr hs b]
  rfl

end SpinGap.Pilot.Wightman.System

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

/-- Each index, including the derivative, is expressed in the same
frame. The argument q is already in the new coordinates. -/
def rotatedJet (D : Direction) (q : Four) : Jet E :=
  fun i j k => W.jet (A.multiplet.label (Corr.toTime (normal D) (stressArg j k)))
    (Corr.quarter (normal D) (U i)) q

def curlState (D : Direction) (q : Four) (i j k : Ix) :=
  adjust (A.rotatedJet D q) i j k

theorem curl_shift (hw : W.Fixed) (D : Direction) (i j k : Ix) {q : Four} (hq : 0 < q.1)
    {s : ℝ} (hs : 0 ≤ s) (b : Space3) :
    A.curlState D (q + (s,b)) i j k =
      A.input.R.U 0 s (d.spectral.A.T (0,b) (A.curlState D q i j k)) := by
  let B := (A.input.R.U 0 s).comp (d.spectral.A.T (0,b))
  change adjust _ _ _ _ = B.toLinearMap (adjust _ _ _ _)
  rw [map_adjust]
  apply congrArg (fun f => adjust f i j k)
  funext u v w
  exact System.jet_shift A hw _ _ hq hs b

lemma jet_test (D : Direction) (q : Four) (i j k : Ix) :
    A.rotatedJet D q i j k =
      (gamma D j * gamma D k) • Stress.D A.operators (exchange D j) (exchange D k)
        (Corr.onMom (Joint.mult (Curl.form (Corr.quarter (normal D) (U i))) (Corr.oneTest q))) := by
  rw [rotatedJet,A.quarter_label,W.jet_field,TensorWightman.QFT.Wightman.System.vec]
  simp only [_root_.map_smul,LinearMap.smul_apply,Submodule.coe_smul_of_tower]
  rfl

def phasePacket (q p : Four) := Corr.oneTest q (Corr.down p) * Complex.I

lemma jet_diagonal (D : Direction) (q : Four) (i j k : Ix) :
    let F := Null.F d.spectral
    ∀ᵐ x ∂F.measure, F.ψ (A.rotatedJet D q i j k) x =
      jetSymbol D (phasePacket q (F.momentum x)) (KL.lower (F.momentum x))
        (Null.A A.operators x) i j k := by
  let F := Null.F d.spectral
  let f := Corr.onMom (Joint.mult (Curl.form (Corr.quarter (normal D) (U i))) (Corr.oneTest q))
  let T := Stress.D A.operators (exchange D j) (exchange D k)
  have ht : Intertwines d.spectral.A T :=
    A.operators.momentum_cov (Stress.label (exchange D j) (exchange D k))
  filter_upwards [Source.psi_smul F (gamma D j * gamma D k) (T f),
    F.value d.spectral.coefficients d.spectral.positive ht f] with x h₁ h₂
  rw [A.jet_test]
  change F.ψ ((gamma D j * gamma D k) • T f) x = _
  rw [h₁,h₂]
  change _ = _ * F.amplitude T x
  dsimp only [f]
  rw [Corr.onMom_apply,Joint.mult_apply,form_quarter]
  unfold phasePacket
  ring

theorem curl_diagonal (D : Direction) (q : Four) (i j k : Ix) :
    let F := Null.F d.spectral
    ∀ᵐ x ∂F.measure, F.ψ (A.curlState D q i j k) x =
      phasePacket q (F.momentum x) * phase3 D i j k *
        Polarization.curl (KL.lower (F.momentum x)) (Null.A A.operators x)
          (exchange D i) (exchange D j) (exchange D k) := by
  let F := Null.F d.spectral
  have h : ∀ᵐ x ∂F.measure, ∀ i j k, F.ψ (A.rotatedJet D q i j k) x =
      jetSymbol D (phasePacket q (F.momentum x)) (KL.lower (F.momentum x))
        (Null.A A.operators x) i j k := by
    simp only [ae_all_iff]
    exact A.jet_diagonal D q
  filter_upwards [h,psi_adjust F (A.rotatedJet D q) i j k] with x hx hh
  rw [curlState,hh,← adjust_symbol]
  exact congrArg (fun f => adjust f i j k) (funext fun u => funext fun v => funext (hx u v))

theorem curl_created (D : Direction) (q : Four) (i j k : Ix) :
    A.input.R.Created (A.curlState D q i j k) :=
  Diagonal.Resolution.created_symbol (R := A.input.R)
    (exchange D i) (exchange D j) (exchange D k)
    (g := fun x => phasePacket q ((Null.F d.spectral).momentum x) * phase3 D i j k)
    (A.curl_diagonal D q i j k)

lemma phasePacket_unit {p : Four} (hp : p ∈ cone) :
    phasePacket (1,0) p = ↑(Real.exp (-p.1)) * Complex.I := by
  rw [phasePacket,Curl.on_time zero_lt_one hp,one_mul]

theorem curl_unit (D : Direction) (i j k : Ix) :
    let F := Null.F d.spectral
    ∀ᵐ x ∂F.measure, F.ψ (A.curlState D (1,0) i j k) x =
      ↑(Real.exp (-(F.momentum x).1)) * Complex.I * phase3 D i j k *
        Polarization.curl (KL.lower (F.momentum x)) (Null.A A.operators x)
          (exchange D i) (exchange D j) (exchange D k) := by
  let F := Null.F d.spectral
  filter_upwards [A.curl_diagonal D (1,0) i j k,
    F.supported closed_cone.measurableSet d.spectral.positive] with x h hp
  rw [h,phasePacket_unit hp]

end SpinGap.Pilot.Wightman.StressTensor
