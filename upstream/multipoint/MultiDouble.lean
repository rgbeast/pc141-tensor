module

public import MultiMirror

@[expose] public section

/-! The mixed four-block identity before taking linear combinations or test integrals. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Multi
open Profile Tube
open Fields (Args)
open Pairing
variable {n : ℕ} {Tag : Type} {r : Tag → ℕ} {F G : Config r} {a : Axis}

/-- The joint domain for one original-time word, after shifting a spatial
reflection plane to the origin. -/
structure Corner (a : Axis) (F : Config r) : Prop where
  upper : Upper F
  behind : Behind a F

lemma empty_corner (a : Axis) : Corner a (0 : Config r) := by
  constructor <;> simp [Upper,Behind,Simple]

def delay (s : ℝ) := translate (r := r) (s/2,0)
def pair (s : ℝ) (F G : Config r) := theta (delay s F) + delay s G
def fixed (a : Axis) (F G : Config r) := F + rho a G

lemma Corner.delay {s : ℝ} (h : Corner a F) (hs : 0 ≤ s) : Corner a (Multi.delay s F) :=
  ⟨h.upper.translate (v := (s/2,0)) (div_nonneg hs zero_le_two), h.behind.shift (s/2)⟩

lemma Corner.pair (h : Corner a F) (g : Corner a G) {s : ℝ} (hs : 0 ≤ s) :
    Behind a (Multi.pair s F G) :=
  (h.delay hs).behind.theta.merge (g.delay hs).behind
    ((h.delay hs).upper.separate (g.delay hs).upper)

lemma Corner.fixed (h : Corner a F) (g : Corner a G) : Upper (Multi.fixed a F G) :=
  h.upper.merge (g.upper.rho a) (h.behind.separate g.behind.ahead)

lemma regroup (a : Axis) (s : ℝ) (F G H K : Config r) :
    pair s F G + rho a (pair s H K) =
    theta (delay s (fixed a F H)) + delay s (fixed a G K) := by
  simp only [pair,delay,fixed,rho_add,rho_theta,rho_time,translate_add,theta_add]
  ac_rfl

end SpinGap.Pilot.Multi

namespace SpinGap.Pilot.Wightman.Multiplet
open Profile Tube
open Multi
open Fields (Args turn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : Wightman.System d L} {n : ℕ}
    {Tag : Type} {r : Tag → ℕ} (M : Wightman.Multiplet W r)

open Diagonal
variable {a : Axis} {F G H K : Config r} (A : StressTensor W)

lemma half_heat (R : Resolution E) {s : ℝ} (hs : 0 ≤ s) (v w : E) :
    ⟪R.U 0 (s/2) v,R.U 0 (s/2) w⟫_ℂ = ⟪v,R.U 0 s w⟫_ℂ := by
  have hs' := div_nonneg hs zero_le_two
  have h : R.U 0 s = R.U 0 (s/2) * R.U 0 (s/2) := by
    simpa only [add_halves] using! R.semigroup hs' hs'
  have he : ⟪R.U 0 (s/2) v,R.U 0 (s/2) w⟫_ℂ =
      ⟪v,R.U 0 (s/2) (R.U 0 (s/2) w)⟫_ℂ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (R.sa (Resolution.heat_ok le_rfl (s/2)))) v _
  rw [he,h,mul_apply_eq_comp]

def left (a : Axis) (s : ℝ) (F G : Config r) :=
  M.axisState a (rho a (Multi.pair s F G))

def joint (a : Axis) (F G : Config r) := M.os (Multi.fixed a F G)

lemma left_insert (hw : W.Fixed) (hf : Corner a F) (hg : Corner a G)
    {s : ℝ} (hs : 0 ≤ s) (hi : Ahead a H) :
    ⟪M.left a s F G,M.axisState a H⟫_ℂ = M.evaluate (Multi.pair s F G + H) :=
  M.across hw (hf.pair hg hs) hi

lemma delay_read (hw : W.Fixed) (hf : Upper F) (hg : Upper G)
    {s : ℝ} (hs : 0 ≤ s) :
    M.evaluate (theta (delay s F) + delay s G) = ⟪M.os F,A.input.R.U 0 s (M.os G)⟫_ℂ := by
  have hp := div_nonneg hs zero_le_two
  have hh (J : Config r) (h : Upper J) : Upper (delay s J) :=
    h.translate (v := (s/2,0)) hp
  rw [← M.os_gram hw (hh F hf) (hh G hg)]
  unfold delay
  rw [M.os_time A hw hf hp,M.os_time A hw hg hp,half_heat _ hs]

/-- All four blocks are free to vary independently. The same identity
therefore applies after smearing and after vacuum subtraction. -/
theorem double (hw : W.Fixed) (hf : Corner a F) (hg : Corner a G)
    (hh : Corner a H) (hk : Corner a K) {s : ℝ} (hs : 0 ≤ s) :
    ⟪M.left a s F G,M.left a s H K⟫_ℂ =
    ⟪M.joint a F H,A.input.R.U 0 s (M.joint a G K)⟫_ℂ := by
  rw [left,left,M.across hw (hf.pair hg hs) (hh.pair hk hs).ahead,Multi.regroup,
    M.delay_read A hw (hf.fixed hh) (hg.fixed hk) hs]
  rfl

end SpinGap.Pilot.Wightman.Multiplet
