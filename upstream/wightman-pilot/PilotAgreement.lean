module

public import PilotGramWords
public import TensorWightman.Euclidean

@[expose] public section

/-! Both Euclidean constructions agree in their common domain.
These statements use the same field labels, smearing convention
and Hilbert space, with no unspecified normalization constant. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Wightman
open Profile Tube
open Fields (Args Index act realBoost wick turn basis)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : System d L} {n : ℕ}
    {Tag : Type} {r : Tag → ℕ}

open Lists (Cut)
open TensorWightman.QFT.Wightman.System (prepend)
open Corr (rt quarter toTime)
open Matrix

def two : Cut 1 1 2 := Cut.step (Cut.start 2)

def pairArgs (u v : Args r) : Fin 2 → Args r := two.join (fun _ => u) (fun _ => v)
def pairGaps (a q : Four) : Points 2 := prepend a (Pair.single q)
export TensorWightman.QFT.Wightman (reflectArg)

lemma pair_values (u v : Args r) : pairArgs u v 0 = u ∧ pairArgs u v 1 = v := ⟨rfl,rfl⟩
lemma pair_times (a q : Four) : pairGaps a q 0 = a ∧ pairGaps a q 1 = q := ⟨rfl,rfl⟩
lemma pair_fuse (x y : Four) :
    two.fuse (Pair.single x) (Pair.single y) = pairGaps (1,0) (y - rt x) := by
  funext i
  fin_cases i <;> rfl

export TensorWightman.QFT.Wightman (reflect_twice)

namespace StressTensor
open TensorWightman.QFT.Wightman.Multiplet (spaceReading reorient)
open TensorWightman.QFT.Wightman.System (independent)
variable (A : StressTensor W)

theorem gram_pair (hw : W.Fixed) (u v : Args Stress.rank)
    {x y : Four} (hx : 0 < x.1) (hy : 0 < y.1) :
    A.multiplet.reading (pairArgs (reflectArg u) v) (pairGaps (1,0) (y - rt x)) =
      Fields.euclid (Stress.kernel A.operators) (y - rt x) (reflectArg u) v := by
  have he := A.multiplet.time two hw (fun _ => u) (fun _ => v)
    (x := Pair.single x) (y := Pair.single y) (fun _ => hx) (fun _ => hy)
  rw [pair_fuse] at he
  refine he.trans ?_
  change ⟪A.state u x,A.state v y⟫_ℂ = _
  rw [state_eq,state_eq]
  exact (A.operators.vectors.time hx hy u v).symm

theorem time_agreement (hw : W.Fixed) (u v : Args Stress.rank)
    {a q : Four} (ha : 0 < a.1) (hq : 0 < q.1) :
    A.multiplet.reading (pairArgs u v) (pairGaps a q) =
      Fields.euclid (Stress.kernel A.operators) q u v := by
  let x : Four := (q.1/2,0)
  let y : Four := (q.1/2,q.2)
  have hx : 0 < x.1 := half_pos hq
  have hy : 0 < y.1 := half_pos hq
  have e : y - rt x = q := by
    apply Prod.ext
    · change q.1/2 - -(q.1/2) = q.1
      ring
    · exact sub_zero q.2
  have h := A.gram_pair hw (reflectArg u) v hx hy
  rw [reflect_twice,e] at h
  refine Eq.trans ?_ h
  exact independent hw (A.multiplet.label ∘ pairArgs u v) (y := Pair.single q)
    ha (b := (1,0)) zero_lt_one (fun _ => hq)

theorem swap {q : Four} (hq : q ≠ 0) (u v : Args Stress.rank) :
    Fields.euclid (Stress.kernel A.operators) q u v =
      Fields.euclid (Stress.kernel A.operators) (-q) v u := by
  have h := (A.operators.inputs A.tensorial).swap (Pair.single_mem hq) u v
  rw [Fields.euclid,Fields.euclid,Prod.snd_neg,Prod.fst_neg,Complex.ofReal_neg]
  exact h

theorem time_reverse (hw : W.Fixed) (u v : Args Stress.rank)
    {a q : Four} (ha : 0 < a.1) (hq : q.1 < 0) :
    A.multiplet.reading (pairArgs v u) (pairGaps a (-q)) =
      Fields.euclid (Stress.kernel A.operators) q u v := by
  have he : q ≠ 0 := by intro e; rw [e] at hq; exact lt_irrefl 0 hq
  rw [A.swap he u v]
  exact A.time_agreement hw v u ha (neg_pos.mpr hq)

theorem space_agreement (hw : W.Fixed) (b : Axis) (u v : Args Stress.rank)
    {a q : Four} (ha : 0 < Pairing.dot b.e a.2) (hq : 0 < Pairing.dot b.e q.2) :
    A.multiplet.spaceReading b (pairArgs u v) (pairGaps a q) =
      Fields.euclid (Stress.kernel A.operators) q u v := by
  have hq' : 0 < (quarter b q).1 := by rw [Corr.quarter_time]; exact hq
  have ha' : 0 < (quarter b a).1 := by rw [Corr.quarter_time]; exact ha
  have hn : q ≠ 0 := by intro e; rw [e,map_zero] at hq'; exact lt_irrefl 0 hq'
  have h := (A.operators.inputs A.tensorial).rotate b (π/2) hn (toTime b u) (toTime b v)
  rw [Corr.toTime_inv,Corr.toTime_inv] at h
  refine Eq.trans ?_ ((A.time_agreement hw (toTime b u) (toTime b v) ha' hq').trans h)
  have ex : b.rotate (pairGaps a q) (π/2) = pairGaps (quarter b a) (quarter b q) := by
    funext i
    fin_cases i <;> rfl
  rw [spaceReading,reorient,pairArgs,two.join_map,ex]
  rfl

/-- Defined exclusively by evaluation of ordered vacuum products.
At equal time we choose the radial direction. Values at coincidence are irrelevant. -/
def orderedPair (q : Four) (u v : Args Stress.rank) :=
  if 0 < q.1 then A.multiplet.reading (pairArgs u v) (pairGaps (1,0) q)
  else if q.1 < 0 then A.multiplet.reading (pairArgs v u) (pairGaps (1,0) (-q))
  else A.multiplet.spaceReading (Pair.radial q.2) (pairArgs u v) (pairGaps q q)

theorem agreement (hw : W.Fixed) {q : Four} (hq : q ≠ 0) (u v : Args Stress.rank) :
    A.orderedPair q u v = Fields.euclid (Stress.kernel A.operators) q u v := by
  unfold orderedPair
  split
  · exact A.time_agreement hw u v zero_lt_one ‹_›
  split
  · exact A.time_reverse hw u v zero_lt_one ‹_›
  have hz : q.1 = 0 := le_antisymm (not_lt.mp ‹¬ 0 < q.1›) (not_lt.mp ‹¬ q.1 < 0›)
  have hs : q.2 ≠ 0 := fun he => hq (Prod.ext hz he)
  have hp : 0 < Pairing.dot (Pair.radial q.2).e q.2 := by
    change 0 < Tensor.longitudinal (Pair.radial q.2) q.2
    rw [Pair.radial_axis]
    exact Pair.radius_pos hs
  exact A.space_agreement hw _ _ _ hp hp

def fromWords (q : Four) := Stress.matrix (A.orderedPair q)
theorem fromWords_eq (hw : W.Fixed) {q : Four} (hq : q ≠ 0) :
    A.fromWords q = A.S q := by
  ext i j : 1
  exact A.agreement hw hq _ _

theorem word_axes (hw : W.Fixed) {q : Four} (hq : q ≠ 0) :
    A.fromWords (quarter alongX q) =
      !![A.fromWords q 1 1, -A.fromWords q 1 0; -A.fromWords q 0 1, A.fromWords q 0 0] ∧
    Tensor.timeSign * A.fromWords (quarter alongX q) =
      Tensor.act Tensor.J (Tensor.spaceSign * A.fromWords q) := by
  rw [quarter,A.fromWords_eq hw (Pair.rotate_ne alongX (π/2) hq),A.fromWords_eq hw hq]
  exact A.axes hq

theorem fromWords_time (hw : W.Fixed) {x y : Four} (hx : 0 < x.1) (hy : 0 < y.1)
    (i j : Tensor.I2) :
    (Tensor.timeSign * A.fromWords (y - rt x)) i j =
      ⟪A.state (Stress.comp i) x,A.state (Stress.comp j) y⟫_ℂ := by
  have hn : y - rt x ≠ 0 := by
    have h := Corr.time_order hx hy
    intro e
    rw [e] at h
    exact lt_irrefl 0 h
  rw [A.fromWords_eq hw hn]
  exact A.time hx hy i j

theorem fromWords_space (hw : W.Fixed) {x y : Four} (hx : 0 < x.2.1) (hy : 0 < y.2.1)
    (i j : Tensor.I2) :
    (Tensor.spaceSign * A.fromWords (y - Corr.rx alongX x)) i j =
      ⟪A.along (Stress.comp i) x,A.along (Stress.comp j) y⟫_ℂ := by
  have hn : y - Corr.rx alongX x ≠ 0 :=
    Corr.rx_ne alongX (by simpa [alongX,Pairing.dot] using! hx)
      (by simpa [alongX,Pairing.dot] using! hy)
  rw [A.fromWords_eq hw hn]
  exact A.space hx hy i j

open Lie (e)
open Curl (second axis1)
def entry (i j : Tensor.I2) (q : Four) := A.fromWords q i j
def readSignal (s : ℝ) :=
  let q := Curl.space s
  ‖second e e (A.entry 1 1) q - second e axis1 (A.entry 1 0) q -
    second axis1 e (A.entry 0 1) q + second axis1 axis1 (A.entry 0 0) q‖

theorem readSignal_eq (hw : W.Fixed) {s : ℝ} (hs : 0 < s) :
    A.readSignal s = A.signal s := by
  have hn : Curl.space s ≠ 0 := fun h => hs.ne' (congrArg (fun q : Four => q.2.1) h)
  have hg (i j : Tensor.I2) :
      A.entry i j =ᶠ[𝓝 (Curl.space s)] Curl.entry (Stress.kernel A.operators) i j := by
    filter_upwards [isOpen_ne.mem_nhds hn] with q hq
    exact congrArg (fun M : Tensor.Block => M i j) (A.fromWords_eq hw hq)
  simp only [readSignal,signal,Curl.spatial,Curl.observable,Curl.local_second e e (hg 1 1),
    Curl.local_second e axis1 (hg 1 0),Curl.local_second axis1 e (hg 0 1),
    Curl.local_second axis1 axis1 (hg 0 0)]

theorem word_rate (hw : W.Fixed) (hn : A.shear ≠ 0) :
    Tendsto (fun s => -Real.log (A.readSignal s) / s) atTop (𝓝 A.input.R.spinEdge) := by
  apply (A.log_rate hn).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  rw [A.readSignal_eq hw hs]

lemma word_decay (hw : W.Fixed) (D : ℝ) :
    Exponential A.readSignal D ↔ Exponential A.signal D := by
  unfold Exponential
  refine exists_congr fun c => and_congr_right fun _ => eventually_congr ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  rw [A.readSignal_eq hw hs]

theorem word_criterion (hw : W.Fixed) {D : ℝ} (hD : 0 < D) :
    Exponential A.readSignal D ↔ A.spin (window D) = 0 :=
  (A.word_decay hw D).trans (A.criterion hD)

theorem word_projection (hw : W.Fixed) {D : ℝ} (hD : 0 < D) :
    Exponential A.readSignal D ↔ d.J.projection (Last.mom ⁻¹' window D) A.shear = 0 :=
  (A.word_decay hw D).trans (A.projection hD)

variable {A} {G : W.Generators} {κ : ℂ}
open Diagonal

theorem Insertions.gap_mass (I : A.Insertions G κ) (hk : κ ≠ 0)
    {H : E →ₗ.[ℂ] E} (hh : Generates d H) {D : ℝ} (hD : 0 < D)
    (hs : A.spin (window D) = 0) :
    IsSelfAdjoint H ∧ H.IsClosed ∧ Dense (H.domain : Set E) ∧
    d.J.projection {p | p 3 ∈ Ioo 0 (D/2)} = 0 ∧
    (∀ z ∈ reducedSpectrum H d.o, z.im = 0 ∧ D/2 ≤ z.re) :=
  A.gap (I.remaining hk) hh hD hs

theorem Insertions.word_gap (I : A.Insertions G κ) (hk : κ ≠ 0)
    {H : E →ₗ.[ℂ] E} (hh : Generates d H) {D : ℝ} (hD : 0 < D)
    (hs : Exponential A.readSignal D) :
    IsSelfAdjoint H ∧ H.IsClosed ∧ Dense (H.domain : Set E) ∧
    d.J.projection {p | p 3 ∈ Ioo 0 (D/2)} = 0 ∧
    (∀ z ∈ reducedSpectrum H d.o, z.im = 0 ∧ D/2 ≤ z.re) :=
  I.gap_mass hk hh hD ((A.word_criterion G.fixed hD).mp hs)

end StressTensor
end SpinGap.Pilot.Wightman
