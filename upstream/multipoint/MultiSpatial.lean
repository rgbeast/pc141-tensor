module

public import MultiUnion

@[expose] public section

/-! Construct the six-face input of the mass-gap criterion directly from a common stress insertion. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Multi
open Profile Tube
open Operator
open Flux (Ix)
open Null (U V entry)
open TensorWightman.QFT.Wightman.Multiplet (multiplier)

/-- The ordinary Euclidean first derivatives, in time-first coordinates. -/
def stressJet (T : Ix → Ix → Four → ℂ) (q : Four) : Jet ℂ :=
  fun i j k => Flux.dg i (T j k) q

def stressCurl (T : Ix → Ix → Four → ℂ) (i j k : Ix) (q : Four) :=
  adjust (stressJet T q) i j k

lemma axis_U (i : Ix) : Flux.axis i = U i := by
  fin_cases i <;> rfl

lemma frame_diff {g : Four → ℂ} {x : Four} (hg : DifferentiableAt ℝ g x)
    (i : Ix) : Flux.dg i g x = Curl.dir (U i) g x := by
  rw [Flux.dg,axis_U,← hg.lineDeriv_eq_fderiv]
  rfl

lemma dir_affine (B : Four →L[ℝ] Four) (u b x : Four) (g : Four → ℂ) :
    Curl.dir u (fun q => g (B (q+b))) x = Curl.dir (B u) g (B (x+b)) := by
  unfold Curl.dir
  apply congrArg (fun f : ℝ → ℂ => deriv f 0)
  funext r
  dsimp only
  rw [add_right_comm,map_add B (x+b),_root_.map_smul]

end SpinGap.Pilot.Multi

namespace SpinGap.Pilot.Wightman.Multiplet
open Profile Tube
open Multi
open Fields (Args turn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : Wightman.System d L} {n : ℕ}
    {Tag : Type} {r : Tag → ℕ} (M : Wightman.Multiplet W r)
open Operator
open Flux (Ix)
open Null (U V entry)
open TensorWightman.QFT.Wightman.Multiplet (multiplier)

open Modes
variable {A : StressTensor W}

lemma one_analytic (w : E) (l : L) {x : Four} (hx : 0 < x.1) :
    AnalyticAt ℝ (fun q => ⟪w,W.oneField l q⟫_ℂ) x :=
  (W.analytic (fun _ : Fin 1 => l) w (Pair.single x) (fun _ => hx)).comp
    (Pair.singletonCLM.analyticAt x)

lemma jet_germ {g : Four → ℂ} {q : Four} (B : Four →L[ℝ] Four) (b : Four)
    (w : E) (l : L) (hx : 0 < (B (q+b)).1)
    (he : g =ᶠ[𝓝 q] fun x => ⟪w,W.oneField l (B (x+b))⟫_ℂ) (i : Ix) :
    Flux.dg i g q = ⟪w,W.jet l (B (U i)) (B (q+b))⟫_ℂ := by
  have ha : AnalyticAt ℝ (fun x => B (x+b)) q :=
    (B.analyticAt _).comp (analyticAt_id.add analyticAt_const)
  have hg := ((one_analytic (W := W) w l hx).comp (f := fun x => B (x+b)) ha).congr he.symm
  rw [frame_diff hg.differentiableAt,Curl.local_dir _ he,
    dir_affine B _ b q (fun x => ⟪w,W.oneField l x⟫_ℂ)]
  exact W.weak_jet (innerSL ℂ w) _ _ hx

lemma curl_germ {T : Ix → Ix → Four → ℂ} {q : Four} (D : Direction) (b : Four)
    (w : E) (hx : 0 < (Corr.quarter (normal D) (q+b)).1)
    (he : ∀ j k, T j k =ᶠ[𝓝 q] fun x =>
      ⟪w,A.state (Corr.toTime (normal D) (stressArg j k))
        (Corr.quarter (normal D) (x+b))⟫_ℂ) (i j k : Ix) :
    stressCurl T i j k q =
      ⟪w,A.curlState D (Corr.quarter (normal D) (q+b)) i j k⟫_ℂ := by
  rw [StressTensor.curlState,inner_adjust,stressCurl]
  apply congrArg (fun f => adjust f i j k)
  funext u v z
  exact jet_germ (W := W) _ b w _ hx (he v z) u

lemma face_strict (D : Direction) {R : ℝ} {q : Four}
    (hq : R < Pairing.dot (normal D).e q.2) :
    0 < (Corr.quarter (normal D) (q + offset D R)).1 := by
  rw [Corr.quarter_time,Prod.snd_add,offset,dot_add',dot_scale',(normal D).unit,
    mul_one,← sub_eq_add_neg]
  exact sub_pos.mpr hq

lemma face_open (D : Direction) (R : ℝ) :
    IsOpen {q : Four | R < Pairing.dot (normal D).e q.2} := by
  apply isOpen_lt continuous_const
  simp only [Pairing.dot]
  fun_prop

namespace Contains

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
variable {M} (J : M.Contains A)
variable {P : Y → Config r} {c : Y → ℂ} {R s : ℝ}

def stress (P : Y → Config r) (c : Y → ℂ) (s : ℝ) (i j : Ix) (q : Four) :=
  M.profile μ s P c (single (J.put (stressArg i j)) q)

def K (P : Y → Config r) (c : Y → ℂ) (s : ℝ) :=
  stressCurl (J.stress μ P c s)

def middle (P : Y → Config r) (c : Y → ℂ) (j : Fin 3) (s : ℝ) (x : Space3) : ℂ :=
  ∫ τ : ℝ, (Flux.Window.η τ : ℂ) * J.K μ P c s j.succ 0 0 (τ,x)

theorem stress_face (hw : W.Fixed) (h : Moving P) (hc : Continuous c)
    (hp : ∀ x, Upper (P x)) (hr : ∀ x, Inside R (P x)) (hs : 0 ≤ s)
    (D : Direction) {q : Four} (hq : R < Pairing.dot (normal D).e q.2) (i j : Ix) :
    J.stress μ P c s i j q =
      ⟪M.faceLeft μ D R s P c,
        A.state (Corr.toTime (normal D) (stressArg i j))
          (Corr.quarter (normal D) (q + offset D R))⟫_ℂ := by
  rw [stress,M.face_one μ hw h hc hp hr hs D _ hq,J.rotate hw _ _ (face_strict D hq)]

theorem curl_face (hw : W.Fixed) (h : Moving P) (hc : Continuous c)
    (hp : ∀ x, Upper (P x)) (hr : ∀ x, Inside R (P x)) (hs : 0 ≤ s)
    (D : Direction) {q : Four} (hq : R < Pairing.dot (normal D).e q.2) (i j k : Ix) :
    J.K μ P c s i j k q =
      ⟪M.faceLeft μ D R s P c,A.curlState D (Corr.quarter (normal D) (q + offset D R)) i j k⟫_ℂ := by
  apply curl_germ D _ _ (face_strict D hq)
  intro b c'
  filter_upwards [(face_open D R).eventually_mem hq] with x hx
  exact J.stress_face μ hw h hc hp hr hs D hx b c'

theorem curl_read (hw : W.Fixed) (h : Moving P) (hc : Continuous c)
    (hp : ∀ x, Upper (P x)) (hr : ∀ x, Inside R (P x)) (hs : 0 ≤ s)
    (D : Direction) {t : ℝ} (ht : 0 ≤ t) (τ : ℝ) (y : Plane) (i j k : Ix) :
    J.K μ P c s i j k (τ,position D (R+1+t) y) =
      ⟪M.faceLeft μ D R s P c,A.curlState D (1+t,StressTensor.tangent D y τ) i j k⟫_ℂ := by
  have hq : R < Pairing.dot (normal D).e (facePoint D R τ t y).2 := by
    rw [facePoint,position_dot]
    linarith
  have he := J.curl_face μ hw h hc hp hr hs D hq i j k
  rw [face_relative,face_quarter] at he
  exact he

/-- The right-hand side of the spatial representation is defined in the
original Hilbert space, with a single fixed vector on each face. -/
def face (hw : W.Fixed) (D : Direction) (h : Moving P) (hc : Continuous c)
    (hp : ∀ x, Upper (P x)) (hr : ∀ x, Inside R (P x)) : SpatialFace A.input.R where
  pair s := M.faceLeft μ D R s P c
  fixed := M.faceFixed μ D R P c
  reflection := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
    exact M.face_double μ A hw h hc hp hr hs D
  Z j := A.sourceVector D j.succ 0 0
  source j := A.source_created D j.succ 0 0 hw _
  parallel j := A.source_parallel D j.succ 0 0 hw

/-- Equation (10) for the same centered, differentiated stress insertion
on all six faces. No spatial or spectral reading is assumed. -/
def spatial (hw : W.Fixed) (h : Moving P) (hc : Continuous c)
    (hp : ∀ x, Upper (P x)) (hR : 0 < R) (hr : ∀ x, Inside R (P x)) :
    Operator.Spatial A.input.R (J.middle μ P c) where
  radius := R + 1
  pos := by positivity
  side D := face (M := M) (A := A) μ hw D h hc hp hr
  insert := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs D y t ht j
    exact A.source_read D j.succ 0 0 hw ht y (M.faceLeft μ D R s P c)
      (fun τ => J.K μ P c s j.succ 0 0 (τ,position D (R+1+t) y))
      (fun τ => J.curl_read μ hw h hc hp hr hs D ht τ y j.succ 0 0)

def wordMiddle (J : M.Contains A) (φ : Smear n) (u : Fin n → Args r) :=
  J.middle (domainMeasure φ) (gapWord φ u) (density φ)

def wordSpatial (J : M.Contains A) (hw : W.Fixed) (φ : Smear n) (u : Fin n → Args r) :
    Operator.Spatial A.input.R (J.wordMiddle φ u) :=
  J.spatial (domainMeasure φ) hw (word_moves φ u) (density_cont φ)
    (word_upper φ u) (word_radius φ u).choose_spec.1 (word_radius φ u).choose_spec.2

end Contains

/-- All smearings, with independent stress labels adjoined to the
original generating fields. -/
def physicalSpatial (M : Multiplet W r) (A : StressTensor W) (hw : W.Fixed)
    (φ : Smear n) (u : Fin n → Args r) :
    Operator.Spatial A.input.R ((M.contains A).wordMiddle φ (original ∘ u)) :=
  (M.contains A).wordSpatial hw φ (original ∘ u)

end SpinGap.Pilot.Wightman.Multiplet
