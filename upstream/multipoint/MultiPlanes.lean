module

public import MultiSmear

@[expose] public section

/-! Simultaneous separation on the six faces of a cube and translation of each plane to zero. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Multi
open Profile Tube
open Fields (Args)
open Pairing (dot)
variable {n : ℕ} {Tag : Type} {r : Tag → ℕ} {F G : Config r} {a : Axis}
open Operator Modes

def normal (D : Direction) : Axis where
  e := position D 1 0
  unit := by
    rcases D with ⟨i,b⟩
    fin_cases i <;> cases b <;> simp [position,dot]

def foot (D : Direction) (y : Plane) := position D 0 y

def offset (D : Direction) (R : ℝ) : Four := (0,(-R) • (normal D).e)

lemma foot_cont (D : Direction) : Continuous (foot D) := by
  change Continuous (fun y => foot D y)
  rcases D with ⟨i,b⟩
  fin_cases i <;> cases b <;> simp [foot,position,continuous_fst,continuous_snd,continuous_const] <;> fun_prop

lemma foot_zero (D : Direction) : foot D 0 = 0 := by
  rcases D with ⟨i,b⟩
  fin_cases i <;> cases b <;> simp [foot,position]

lemma foot_dot (D : Direction) (y : Plane) : dot (normal D).e (foot D y) = 0 := by
  rcases D with ⟨i,b⟩
  fin_cases i <;> cases b <;> simp [foot,normal,position,dot]

lemma position_split (D : Direction) (r : ℝ) (y : Plane) :
    position D r y = foot D y + r • (normal D).e := by
  rcases D with ⟨i,b⟩
  fin_cases i <;> cases b <;> simp [foot,normal,position,Prod.smul_mk,Prod.mk_add_mk]

lemma position_dot (D : Direction) (r : ℝ) (y : Plane) : dot (normal D).e (position D r y) = r := by
  rw [position_split,dot_add',foot_dot,dot_scale',(normal D).unit,mul_one,zero_add]

lemma normal_bound (D : Direction) (v : Space3) : dot (normal D).e v ≤ ‖v‖ := by
  rcases D with ⟨i,b⟩
  rcases v with ⟨x,y,z⟩
  fin_cases i <;> cases b <;> simp [normal,position,dot,Prod.norm_def,Real.norm_eq_abs,le_max_iff] <;>
    first | left; exact le_abs_self _ | left; exact neg_le_abs _ |
      right; left; exact le_abs_self _ | right; left; exact neg_le_abs _ |
      right; right; exact le_abs_self _ | right; right; exact neg_le_abs _

lemma face_behind (D : Direction) {R : ℝ} (h : Upper F) (g : Inside R F) :
    Corner (normal D) (translate (offset D R) F) := by
  have ht := h.translate (v := offset D R) le_rfl
  refine ⟨ht,ht.1,fun z hz => ?_⟩
  obtain ⟨e,he,rfl⟩ := mem_change.mp hz
  change dot (normal D).e (e.2.2 + (-R) • (normal D).e) < 0
  rw [dot_add',dot_scale',(normal D).unit,mul_one,← sub_eq_add_neg,sub_neg]
  exact (normal_bound D _).trans_lt (g e he)

def facePoint (D : Direction) (R τ t : ℝ) (y : Plane) : Four :=
  (τ,position D (R+1+t) y)

lemma face_relative (D : Direction) (R τ t : ℝ) (y : Plane) :
    facePoint D R τ t y + offset D R = (τ,position D (1+t) y) := by
  apply Prod.ext
  · exact add_zero _
  · change position D (R+1+t) y + (-R) • (normal D).e = _
    rw [position_split,add_assoc,← add_smul,show R+1+t + -R = 1+t by ring,← position_split]

lemma face_quarter (D : Direction) (r τ : ℝ) (y : Plane) :
    Corr.quarter (normal D) (τ,position D r y) =
      (r,foot D y + (-τ) • (normal D).e) := by
  apply Prod.ext
  · exact (Corr.quarter_time _ _).trans (position_dot D r y)
  · rw [Corr.quarter,Pair.rotate_space]
    simp only [Tensor.longitudinal,Real.cos_pi_div_two,Real.sin_pi_div_two,position_dot]
    rw [position_split,add_assoc,← add_smul]
    congr 2
    ring

def single (u : Args r) (x : Four) : Config r := {(u,x)}

lemma simple_single (u : Args r) (x : Four) : Simple (single u x) := by
  simp [Simple,single]

lemma single_ahead (u : Args r) {x : Four} (hx : 0 < dot a.e x.2) :
    Ahead a (single u x) := by
  refine ⟨simple_single _ _,?_⟩
  simpa only [single,Multiset.mem_singleton,forall_eq] using! hx

lemma translate_single (u : Args r) (x v : Four) :
    translate v (single u x) = single u (x+v) := change_one _ _ _ _

lemma orient_single (u : Args r) (x : Four) (a : Axis) :
    orient a (single u x) = single (Corr.toTime a u) (Corr.quarter a x) :=
  change_one _ _ _ _

lemma delay_translate (v : Four) (s : ℝ) (F : Config r) :
    delay s (translate v F) = translate v (delay s F) := by
  rw [delay,translate_translate,translate_translate,add_comm]

lemma pair_translate (b : Space3) (s : ℝ) (F G : Config r) :
    pair s (translate (0,b) F) (translate (0,b) G) =
      translate (0,b) (pair s F G) := by
  rw [pair,delay_translate,delay_translate,theta_space,← translate_add]
  rfl

lemma slot_translate (v : Four) (b : Bool) (F : Config r) :
    slot b (translate v F) = translate v (slot b F) := by
  cases b
  · rfl
  · exact (change_zero _ _).symm

lemma choices_translate {Y : Type} (v : Four) (P : Y → Config r) (p : Y × Bool) :
    choices (fun y => translate v (P y)) p = translate v (choices P p) :=
  slot_translate _ _ _

end SpinGap.Pilot.Multi

namespace SpinGap.Pilot.Wightman.Multiplet
open TensorWightman.QFT.Wightman.Multiplet (axisState schwinger)
open Profile Tube
open Multi
open Fields (Args turn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : Wightman.System d L} {n : ℕ}
    {Tag : Type} {r : Tag → ℕ} (M : Wightman.Multiplet W r)

open Operator Modes

lemma eval_all_translate (hw : W.Fixed) (F : Config r) (v : Four) :
    M.evaluate (Multi.translate v F) = M.evaluate F := by
  by_cases h : Simple F
  · exact M.evaluate_translate hw h v
  obtain ⟨n,u,x,rfl⟩ := represent F
  rw [simple_pack] at h
  have hi : ¬Injective ((fun z => z+v) ∘ x) :=
    fun hh => h (fun _ _ he => hh (congrArg (· + v) he))
  rw [Multi.translate,change_pack,M.evaluate_pack hw,M.evaluate_pack hw,
    schwinger,dite_eq_right hi,schwinger,dite_eq_right h]

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
variable {P : Y → Config r} {c : Y → ℂ}

omit [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y] [BorelSpace Y]
    [IsFiniteMeasure μ] in
theorem profile_translate (hw : W.Fixed) (b : Space3) (s : ℝ) (H : Config r) :
    M.profile μ s (fun y => Multi.translate (0,b) (P y)) c (Multi.translate (0,b) H) =
      M.profile μ s P c H := by
  unfold profile
  apply integral_congr_ae
  filter_upwards with p
  simp only [coefficients,choices_translate,M.eval_all_translate hw,pair_translate,← translate_add]

def faceLeft (D : Direction) (R s : ℝ) (P : Y → Config r) (c : Y → ℂ) :=
  M.centeredLeft μ (normal D) s (fun y => Multi.translate (offset D R) (P y)) c

def faceFixed (D : Direction) (R : ℝ) (P : Y → Config r) (c : Y → ℂ) :=
  M.centeredFixed μ (normal D) (fun y => Multi.translate (offset D R) (P y)) c

variable {R s : ℝ}

theorem face_double (A : StressTensor W) (hw : W.Fixed)
    (h : Moving P) (hc : Continuous c) (hp : ∀ x, Upper (P x)) (hr : ∀ x, Inside R (P x))
    (hs : 0 ≤ s) (D : Direction) :
    ⟪M.faceLeft μ D R s P c,M.faceLeft μ D R s P c⟫_ℂ =
    ⟪M.faceFixed μ D R P c,A.input.R.U 0 s (M.faceFixed μ D R P c)⟫_ℂ :=
  M.centered_double μ A hw (h.translate (v := fun _ => offset D R) continuous_const)
    hc (fun x => face_behind D (hp x) (hr x)) hs

theorem face_insert (hw : W.Fixed) (h : Moving P) (hc : Continuous c)
    (hp : ∀ x, Upper (P x)) (hr : ∀ x, Inside R (P x)) (hs : 0 ≤ s)
    (D : Direction) (H : Config r) (hi : Ahead (normal D) (Multi.translate (offset D R) H)) :
    M.profile μ s P c H =
    ⟪M.faceLeft μ D R s P c,M.axisState (normal D) (Multi.translate (offset D R) H)⟫_ℂ := by
  rw [faceLeft,M.centered_insert μ hw (h.translate (v := fun _ => offset D R) continuous_const)
      hc (fun x => face_behind D (hp x) (hr x)) hs hi]
  exact (M.profile_translate μ hw _ s _).symm

theorem face_one (hw : W.Fixed) (h : Moving P) (hc : Continuous c)
    (hp : ∀ x, Upper (P x)) (hr : ∀ x, Inside R (P x)) (hs : 0 ≤ s)
    (D : Direction) (u : Args r) {q : Four} (hq : R < Pairing.dot (normal D).e q.2) :
    M.profile μ s P c (single u q) =
    ⟪M.faceLeft μ D R s P c,M.os (single (Corr.toTime (normal D) u)
      (Corr.quarter (normal D) (q + offset D R)))⟫_ℂ := by
  have hi : Ahead (normal D) (Multi.translate (offset D R) (single u q)) := by
    rw [translate_single]
    apply single_ahead
    rw [Prod.snd_add,offset,dot_add',dot_scale',(normal D).unit,mul_one,← sub_eq_add_neg]
    exact sub_pos.mpr hq
  rw [M.face_insert μ hw h hc hp hr hs D _ hi,translate_single,axisState,orient_single]

end SpinGap.Pilot.Wightman.Multiplet
