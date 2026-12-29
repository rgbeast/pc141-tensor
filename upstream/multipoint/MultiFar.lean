module

public import MultiSpatial

@[expose] public section

/-! A compact superposition entirely on one side of a plane, without an intrinsic time ordering. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Multi
open Profile Tube
open Fields (Args)
open Operator Modes
variable {Tag : Type} {r : Tag → ℕ} {F : Config r} {R : ℝ}

lemma separated_face (D : Direction) (h : Simple F) (g : Inside R F) :
    Behind (normal D) (translate (offset D R) F) := by
  refine ⟨h.translate _,fun z hz => ?_⟩
  obtain ⟨e,he,rfl⟩ := mem_change.mp hz
  change Pairing.dot (normal D).e (e.2.2 + (-R) • (normal D).e) < 0
  rw [dot_add',dot_scale',(normal D).unit,mul_one,← sub_eq_add_neg,sub_neg]
  exact (normal_bound D _).trans_lt (g e he)

lemma rotated_simple (D : Direction) (h : Simple F) : Simple (orient (normal D) F) :=
  h.orient _

end SpinGap.Pilot.Multi

namespace SpinGap.Pilot.Wightman.Multiplet
open TensorWightman.QFT.Wightman.Multiplet (schwinger)
open TensorWightman.QFT.Wightman.Multiplet (axisState)
open Profile Tube
open Multi
open Fields (Args turn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : Wightman.System d L} {n : ℕ}
    {Tag : Type} {r : Tag → ℕ} (M : Wightman.Multiplet W r)

open Operator Modes
open Flux (Ix)
variable {A : StressTensor W}

lemma one_beyond (hw : W.Fixed) (D : Direction) {R : ℝ} {F : Config r}
    (hf : Simple F) (hi : Inside R F) (u : Args r) {q : Four}
    (hq : R < Pairing.dot (normal D).e q.2) :
    M.evaluate (F + single u q) =
      ⟪M.axisState (normal D) (rho (normal D) (Multi.translate (offset D R) F)),
        M.os (single (Corr.toTime (normal D) u) (Corr.quarter (normal D) (q+offset D R)))⟫_ℂ := by
  have h : Ahead (normal D) (Multi.translate (offset D R) (single u q)) := by
    rw [translate_single]
    apply single_ahead
    rw [← Corr.quarter_time]
    exact face_strict D hq
  have e := M.across hw (separated_face D hf hi) h
  rw [← translate_add,M.eval_all_translate hw,translate_single,axisState,axisState,orient_single] at e
  exact e.symm

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  (μ : Measure Y) [IsFiniteMeasure μ] {R : ℝ} {P : Y → Config r} {c : Y → ℂ}

def rear (D : Direction) (R : ℝ) (P : Y → Config r) (c : Y → ℂ) :=
  ∫ y, conj (c y) • M.axisState (normal D)
    (rho (normal D) (Multi.translate (offset D R) (P y))) ∂μ

def insertion (P : Y → Config r) (c : Y → ℂ) (u : Args r) (q : Four) :=
  ∫ y, c y * M.evaluate (P y + single u q) ∂μ

theorem insertion_far (hw : W.Fixed) (h : Moving P) (hc : Continuous c)
    (hp : ∀ y, Simple (P y)) (hr : ∀ y, Inside R (P y))
    (D : Direction) (u : Args r) {q : Four} (hq : R < Pairing.dot (normal D).e q.2) :
    M.insertion μ P c u q =
      ⟪M.rear μ D R P c,M.os (single (Corr.toTime (normal D) u)
        (Corr.quarter (normal D) (q + offset D R)))⟫_ℂ := by
  have hv := M.moving_os hw
    (((h.translate (v := fun _ => offset D R) continuous_const).rho (normal D)).orient (normal D))
    (fun y => (separated_face D (hp y) (hr y)).ahead.upper)
  have ht : Continuous (fun y => conj (c y) • M.axisState (normal D)
      (rho (normal D) (Multi.translate (offset D R) (P y)))) := hc.star.smul hv
  rw [rear,inner_avg _ ht,insertion]
  apply integral_congr_ae
  filter_upwards with y
  rw [inner_smul_left,starRingEnd_self_apply,M.one_beyond hw D (hp y) (hr y) _ hq]

lemma eval_orient_all (hw : W.Fixed) (a : Axis) (F : Config r) :
    M.evaluate (orient a F) = M.evaluate F := by
  by_cases h : Simple F
  · exact M.evaluate_orient hw a h
  obtain ⟨n,u,x,rfl⟩ := represent F
  rw [simple_pack] at h
  have hi : ¬Injective (Corr.quarter a ∘ x) :=
    fun hh => h (fun _ _ he => hh (congrArg (Corr.quarter a) he))
  rw [orient,change_pack,M.evaluate_pack hw,M.evaluate_pack hw,
    schwinger,dite_eq_right hi,schwinger,dite_eq_right h]

omit [TopologicalSpace Y] [CompactSpace Y] [BorelSpace Y] [IsFiniteMeasure μ] in
lemma insertion_rotate (hw : W.Fixed) (a : Axis) (u : Args r) (q : Four) :
    M.insertion μ P c u q =
      M.insertion μ (orient a ∘ P) c (Corr.toTime a u) (Corr.quarter a q) := by
  unfold insertion
  apply integral_congr_ae
  filter_upwards with y
  rw [← M.eval_orient_all hw a (P y + single u q),orient_add,orient_single]
  rfl

namespace Contains
variable {M} (J : M.Contains A)

def wide (P : Y → Config r) (c : Y → ℂ) (i j : Ix) :=
  M.insertion μ P c (J.put (stressArg i j))

theorem wide_far (hw : W.Fixed) (h : Moving P) (hc : Continuous c)
    (hp : ∀ y, Simple (P y)) (hr : ∀ y, Inside R (P y)) (D : Direction)
    {q : Four} (hq : R < Pairing.dot (normal D).e q.2) (i j : Ix) :
    J.wide μ P c i j q =
      ⟪M.rear μ D R P c,A.state (Corr.toTime (normal D) (stressArg i j))
        (Corr.quarter (normal D) (q + offset D R))⟫_ℂ := by
  rw [wide,M.insertion_far μ hw h hc hp hr D _ hq,J.rotate hw _ _ (face_strict D hq)]

lemma wide_germ (hw : W.Fixed) (h : Moving P) (hc : Continuous c)
    (hp : ∀ y, Simple (P y)) (hr : ∀ y, Inside R (P y)) (D : Direction)
    {q : Four} (hq : R < Pairing.dot (normal D).e q.2) (i j : Ix) :
    J.wide μ P c i j =ᶠ[𝓝 q] fun x =>
      ⟪M.rear μ D R P c,A.state (Corr.toTime (normal D) (stressArg i j))
        (Corr.quarter (normal D) (x + offset D R))⟫_ℂ := by
  filter_upwards [(face_open D R).eventually_mem hq] with x hx
  exact J.wide_far μ hw h hc hp hr D hx i j

theorem wide_differentiable (hw : W.Fixed) (h : Moving P) (hc : Continuous c)
    (hp : ∀ y, Simple (P y)) (hr : ∀ y, Inside R (P y)) (D : Direction)
    {q : Four} (hq : R < Pairing.dot (normal D).e q.2) (i j : Ix) :
    DifferentiableAt ℝ (J.wide μ P c i j) q := by
  let f (x : Four) := Corr.quarter (normal D) (x + offset D R)
  have ha : AnalyticAt ℝ f q :=
    ((Pair.rotate (normal D) (π/2)).analyticAt _).comp (analyticAt_id.add analyticAt_const)
  have hh := one_analytic (W := W) (M.rear μ D R P c)
    (A.multiplet.label (Corr.toTime (normal D) (stressArg i j))) (face_strict D hq)
  exact ((hh.comp (f := f) ha).congr (J.wide_germ μ hw h hc hp hr D hq i j).symm).differentiableAt

theorem wide_curl (hw : W.Fixed) (h : Moving P) (hc : Continuous c)
    (hp : ∀ y, Simple (P y)) (hr : ∀ y, Inside R (P y)) (D : Direction)
    {q : Four} (hq : R < Pairing.dot (normal D).e q.2) (i j k : Ix) :
    stressCurl (J.wide μ P c) i j k q =
      ⟪M.rear μ D R P c,A.curlState D (Corr.quarter (normal D) (q + offset D R)) i j k⟫_ℂ :=
  curl_germ D _ _ (face_strict D hq) (J.wide_germ μ hw h hc hp hr D hq) i j k

end Contains
end SpinGap.Pilot.Wightman.Multiplet
