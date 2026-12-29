module

public import PilotRealLines
public import TensorWightman.Tests

@[expose] public section

/-! Rotations on the punctured real Euclidean four-space.
A segment starting in an ordered overlap reaches every nonnegative
time gap. Local commutativity handles the opposite half-space. -/

open Set Filter Topology
open scoped Real
noncomputable section
namespace SpinGap.Pilot.Pair
open Profile Pairing
open Tube (RawTest positive Points)
open Tensor (longitudinal transverse gap gap_pos gap_rotation quarter_bound
  strip perp assemble long_cont perp_cont)
variable {ι : Type} {W : Kernel ι} {R : Rep ι}
    {d : Axis} {q : Four} {θ : ℝ}

lemma center (d : Axis) (ht : |θ| < π) :
    ∃ p : Four, 0 < p.1 ∧ 0 < (rotate d θ p).1 := by
  have hp : 0 < Real.cos (θ/2) := by
    apply Real.cos_pos_of_mem_Ioo
    rw [abs_lt] at ht
    constructor <;> linarith
  refine ⟨(Real.cos (θ/2),Real.sin (θ/2) • d.e),hp,?_⟩
  rw [rotate_time]
  simp only [longitudinal,dot_scale',d.unit,mul_one,← Real.cos_sub]
  rwa [show θ - θ/2 = θ/2 by ring]

lemma E_ordered (h : Data W R) (d : Axis) (ht : |θ| < π)
    (hp : 0 < q.1) (hr : 0 < (rotate d θ q).1) (i j : ι) :
    E W R (rotate d θ q) i j =
    E W R q (R d (θ * Complex.I) i) (R d (θ * Complex.I) j) := by
  rw [E_time W R hr,E_time W R hp,rotate_single]
  exact h.ordered d (fun _ => hp) ht (fun _ => hr) i j

lemma segment_ne (hq : q ≠ 0) (hp : 0 ≤ q.1) {p : Four} (ha : 0 < p.1)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : p + s • (q - p) ≠ 0 := by
  rcases hs.2.eq_or_lt with h|h
  · simpa [h] using! hq
  have ht : 0 < (p + s • (q - p)).1 := by
    simp only [Prod.fst_add,Prod.smul_fst,Prod.fst_sub,smul_eq_mul]
    nlinarith [mul_nonneg hs.1 hp,mul_pos (sub_pos.mpr h) ha]
  exact fun e => ht.ne' (congrArg Prod.fst e)

theorem E_upper (h : Data W R) (d : Axis) (ht : |θ| < π)
    (hq : q ≠ 0) (hp : 0 ≤ q.1) (i j : ι) :
    E W R (rotate d θ q) i j =
    E W R q (R d (θ * Complex.I) i) (R d (θ * Complex.I) j) := by
  obtain ⟨p,ha,hb⟩ := center d ht
  let A := rotate d θ
  let a := q - p
  let C := R d (θ * Complex.I)
  let F (s : ℝ) := E W R (A (p + s • a)) i j
  let G (s : ℝ) := E W R (p + s • a) (C i) (C j)
  have hf : AnalyticOnNhd ℝ F (Icc 0 1) := by
    intro s hs
    have hv := rotate_ne d θ (segment_ne hq hp ha hs)
    change A (p + s • a) ≠ 0 at hv
    rw [map_add,map_smul] at hv
    simpa only [F,map_add,map_smul] using! line_E h (A p) (A a) hv i j
  have hg : AnalyticOnNhd ℝ G (Icc 0 1) := fun _ hs =>
    line_E h p a (segment_ne hq hp ha hs) (C i) (C j)
  have hc : Continuous (fun s : ℝ => p + s • a) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have he : F =ᶠ[𝓝 (0:ℝ)] G := by
    have hp₀ : 0 < (p + (0:ℝ) • a).1 := by simpa
    have hr₀ : 0 < (A (p + (0:ℝ) • a)).1 := by simpa [A]
    filter_upwards [hc.fst.continuousAt.eventually (lt_mem_nhds hp₀),
      (A.continuous.comp hc).fst.continuousAt.eventually (lt_mem_nhds hr₀)] with s hs hs'
    exact E_ordered h d ht hs hs' i j
  have ee := hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_Icc
    (left_mem_Icc.mpr zero_le_one) he (right_mem_Icc.mpr zero_le_one)
  simpa only [F,G,A,C,a,one_smul,add_sub_cancel] using! ee

/-- No time order requirement on either the image or the source. -/
theorem global_rotate (h : Data W R) (d : Axis) (ht : |θ| < π)
    (hq : q ≠ 0) (i j : ι) :
    E W R (rotate d θ q) i j =
    E W R q (R d (θ * Complex.I) i) (R d (θ * Complex.I) j) := by
  rcases le_total 0 q.1 with hp|hn
  · exact E_upper h d ht hq hp i j
  rw [E_swap h (rotate_ne d θ hq) i j,E_swap h hq,← map_neg]
  exact E_upper h d ht (neg_ne_zero.mpr hq) (neg_nonneg.mpr hn) j i

end SpinGap.Pilot.Pair

namespace SpinGap.Pilot.Fields
open Profile
variable {Tag : Type} {r : Tag → ℕ} {W : Pair.Kernel (Index r)}
    {q : Four} {θ : ℝ}

def euclid (W : Pair.Kernel (Index r)) (q : Four) (u v : Args r) := S W q.2 q.1 u v

lemma Inputs.rotate_small (h : Inputs W) (d : Axis) (ht : |θ| < π) (hq : q ≠ 0)
    (i j : Args r) :
    euclid W (Pair.rotate d θ q) i j = euclid W q (turn d θ i) (turn d θ j) := by
  have e := Pair.global_rotate h.data d ht hq (wick i) (wick j)
  rw [wick_turn,wick_turn] at e
  exact e

export TensorWightman.QFT.Fields (turn_sum turn_zero)

lemma Inputs.rotate_nat (h : Inputs W) (d : Axis) (ht : |θ| < π) (hq : q ≠ 0)
    (n : ℕ) (i j : Args r) :
    euclid W (Pair.rotate d (n*θ) q) i j =
      euclid W q (turn d (n*θ) i) (turn d (n*θ) j) := by
  induction n generalizing i j with
  | zero => simp [Pair.rotate_zero,turn_zero]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_comm ((n:ℝ) * θ) θ,← Pair.rotate_add,
      h.rotate_small d ht (Pair.rotate_ne _ _ hq),ih,turn_sum,turn_sum,add_comm]

/-- Tensor covariance for any real angle, on the entire punctured
Euclidean space of differences. In particular a turn can reverse the
time order or take both endpoints to equal Euclidean times. -/
theorem Inputs.rotate (h : Inputs W) (d : Axis) (θ : ℝ) (hq : q ≠ 0)
    (i j : Args r) :
    euclid W (Pair.rotate d θ q) i j = euclid W q (turn d θ i) (turn d θ j) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (|θ| / π)
  have hp : 0 < (n:ℝ) := (div_nonneg (abs_nonneg θ) Real.pi_pos.le).trans_lt hn
  have ht : |θ/n| < π := by
    rw [abs_div,abs_of_pos hp,div_lt_iff₀ hp,mul_comm]
    exact (div_lt_iff₀ Real.pi_pos).mp hn
  simpa only [mul_div_cancel₀ θ hp.ne'] using! h.rotate_nat d ht hq n i j

end SpinGap.Pilot.Fields
