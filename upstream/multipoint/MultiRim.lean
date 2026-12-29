module

public import MultiFar
public import MultiReframe

@[expose] public section

/-! Temporal faces of the four-dimensional cutoff via a preliminary turn of all fields. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Multi
open Profile Tube
open Operator Modes
open Flux (Ix)
variable {Tag : Type} {r : Tag → ℕ} {R : ℝ} {F : Config r}

def Enclosed (R : ℝ) (F : Config r) := ∀ z ∈ F, ‖z.2‖ < R

lemma Enclosed.spatial (h : Enclosed R F) : Inside R F :=
  fun z hz => (norm_snd_le z.2).trans_lt (h z hz)

def initial : Direction := (0,true)
def finalAxis (b : Bool) : Direction := (0,!b)

lemma quarter_initial (q : Four) :
    Corr.quarter (normal initial) q = (q.2.1,-q.1,q.2.2) := by
  apply Prod.ext
  · simp [Corr.quarter_time,normal,initial,position,Pairing.dot]
  · simp [Corr.quarter,Pair.rotate_space,Tensor.longitudinal,initial,normal,position,
      Pairing.dot,Prod.smul_mk]
    apply Prod.ext
    · simp
      ring
    · simp

lemma initial_inside (h : Enclosed R F) : Inside R (orient (normal initial) F) := by
  intro z hz
  obtain ⟨e,he,rfl⟩ := mem_change.mp hz
  change ‖(Corr.quarter (normal initial) e.2).2‖ < R
  have hn := h e he
  rw [quarter_initial]
  simp only [Prod.norm_def,max_lt_iff,norm_neg] at hn ⊢
  exact ⟨hn.1,hn.2.2⟩

lemma initial_location (b : Bool) (r : ℝ) (z : Space3) :
    Corr.quarter (normal initial) (Flux.location (none,b) r z) =
      (z.1,position (finalAxis b) r z.2) := by
  cases b <;> simp [quarter_initial,Flux.location,position,finalAxis]

end SpinGap.Pilot.Multi

namespace SpinGap.Pilot.Wightman.Multiplet.Contains
open Profile Tube
open Multi
open Fields (Args turn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : Wightman.System d L} {n : ℕ}
    {Tag : Type} {r : Tag → ℕ} (M : Wightman.Multiplet W r)

open Operator Modes
open Flux (Ix)
variable {A : StressTensor W} {M}
variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  (μ : Measure Y) [IsFiniteMeasure μ] {R : ℝ} {P : Y → Config r} {c : Y → ℂ}
  (J : M.Contains A)

lemma wide_turn (hw : W.Fixed) (h : Moving P) (hc : Continuous c)
    (hp : ∀ y, Simple (P y)) (hr : ∀ y, Enclosed R (P y)) (D : Direction)
    {q : Four} (hq : R < Pairing.dot (normal D).e (Corr.quarter (normal initial) q).2)
    (i j : Ix) :
    J.wide μ P c i j q = (eps initial i * eps initial j) *
      J.wide μ (orient (normal initial) ∘ P) c (exchange initial i) (exchange initial j)
        (Corr.quarter (normal initial) q) := by
  have h' : Moving (orient (normal initial) ∘ P) := h.orient _
  have hp' := fun y => (hp y).orient (normal initial)
  have hr' := fun y => initial_inside (hr y)
  have ht (u : Args Stress.rank) :
      Corr.toTime (normal initial) (J.put u) = J.put (Corr.toTime (normal initial) u) :=
    J.intertwines _ _
  rw [J.wide_far μ hw h' hc hp' hr' D hq,wide,M.insertion_rotate μ hw (normal initial),
    ht,M.insertion_far μ hw h' hc hp' hr' D _ hq,J.rotate hw _ _ (face_strict D hq),
    A.state_reframe,inner_smul_right]


lemma turn_far (hw : W.Fixed) (h : Moving P) (hc : Continuous c)
    (hp : ∀ y, Simple (P y)) (hr : ∀ y, Enclosed R (P y)) (D : Direction)
    {q : Four} (hq : R < Pairing.dot (normal D).e (Corr.quarter (normal initial) q).2)
    (i j k : Ix) :
    stressCurl (J.wide μ P c) i j k q =
    eps3 initial i j k *
      stressCurl (J.wide μ (orient (normal initial) ∘ P) c)
        (exchange initial i) (exchange initial j) (exchange initial k)
        (Corr.quarter (normal initial) q) := by
  apply curl_reframe
  · exact J.wide_differentiable μ hw (h.orient _) hc
      (fun y => (hp y).orient _) (fun y => initial_inside (hr y)) D hq
  intro a b
  filter_upwards [((Corr.quarter (normal initial)).continuous.continuousAt
    (x := q)).eventually ((face_open D R).eventually_mem hq)] with x hx
  exact J.wide_turn μ hw h hc hp hr D hx a b

lemma far_displaced (hw : W.Fixed) (h : Moving P) (hc : Continuous c)
    (hp : ∀ y, Simple (P y)) (hr : ∀ y, Inside R (P y)) (D : Direction)
    (z : Space3) {t : ℝ} (ht : 0 ≤ t) (i j k : Ix) :
    stressCurl (J.wide μ P c) i j k (z.1,position D (R+1+t) z.2) =
      ⟪M.rear μ D R P c,A.input.R.U 0 t
        (A.curlState D (1,StressTensor.tangent D z.2 z.1) i j k)⟫_ℂ := by
  have hq : R < Pairing.dot (normal D).e (facePoint D R z.1 t z.2).2 := by
    rw [facePoint,position_dot]
    linarith
  have he := J.wide_curl μ hw h hc hp hr D hq i j k
  rw [face_relative,face_quarter,A.curl_displaced _ _ _ _ hw ht] at he
  exact he

/-- The two time faces are rotated into opposite spatial half-spaces.
The scalar from transforming the three indices goes into the left slot. -/
lemma all_faces (hw : W.Fixed) (h : Moving P) (hc : Continuous c)
    (hp : ∀ y, Simple (P y)) (hr : ∀ y, Enclosed R (P y))
    (i j k : Ix) (d₀ : Flux.Normal) :
    ∃ w Z : E, A.input.R.Created Z ∧ ∀ z : Space3,
      ∃ b : Space3, ∃ v : E, A.input.R.Shift b Z v ∧ ∀ t : ℝ, 0 ≤ t →
        stressCurl (J.wide μ P c) i j k (Flux.location d₀ (R+1+t) z) =
        ⟪w,A.input.R.U 0 t v⟫_ℂ := by
  rcases d₀ with ⟨_|l,b⟩
  · let D := finalAxis b
    let a := exchange initial
    let P' := orient (normal initial) ∘ P
    refine ⟨conj (eps3 initial i j k) • M.rear μ D R P' c,
      A.curlState D (1,0) (a i) (a j) (a k),A.curl_created _ _ _ _ _,fun z => ?_⟩
    let w := StressTensor.tangent D z.2 z.1
    refine ⟨w,_,A.curl_parallel D (a i) (a j) (a k) hw w,fun t ht => ?_⟩
    have hq : R < Pairing.dot (normal D).e
        (Corr.quarter (normal initial) (Flux.location (none,b) (R+1+t) z)).2 := by
      rw [initial_location,position_dot]
      linarith
    rw [J.turn_far μ hw h hc hp hr D hq,initial_location,inner_smul_left,
      starRingEnd_self_apply]
    exact congrArg (eps3 initial i j k * ·) (J.far_displaced μ hw (P := P')
      (h.orient _) hc (fun y => (hp y).orient _) (fun y => initial_inside (hr y))
      D z ht (a i) (a j) (a k))
  · let D : Direction := (l,b)
    refine ⟨M.rear μ D R P c,A.curlState D (1,0) i j k,
      A.curl_created _ _ _ _ _,fun z => ?_⟩
    let w := StressTensor.tangent D z.2 z.1
    exact ⟨w,_,A.curl_parallel D i j k hw w,fun t ht =>
      J.far_displaced μ hw h hc hp (fun y => (hr y).spatial) D z ht i j k⟩

def exterior (hw : W.Fixed) (h : Moving P) (hc : Continuous c)
    (hp : ∀ y, Simple (P y)) (hr : ∀ y, Enclosed R (P y))
    (i j k : Ix) :
    Flux.Exterior A.input.R (R+1) (stressCurl (J.wide μ P c) i j k) := by
  choose w Z hZ hz using J.all_faces μ hw h hc hp hr i j k
  exact ⟨w,Z,hZ,hz⟩

end SpinGap.Pilot.Wightman.Multiplet.Contains
