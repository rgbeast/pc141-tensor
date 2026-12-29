module

public import MultiDouble

@[expose] public section

/-! A local description of continuous families with finitely many events in each fiber. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Multi
open Profile Tube
open Fields (Args)
open Pairing
variable {n : ℕ} {Tag : Type} {r : Tag → ℕ} {F G : Config r} {a : Axis}

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Locally a fixed number of fields with fixed tensor arguments and
continuously moving positions. This also allows a disjoint union of
words of different lengths, for example the vacuum subtraction. -/
def Moving (P : X → Config r) := ∀ x,
  ∃ (n : ℕ) (u : Fin n → Args r) (z : X → Points n),
    ContinuousAt z x ∧ P =ᶠ[𝓝 x] fun y => pack u (z y)

variable {P Q : X → Config r}

lemma moving_pack (u : Fin n → Args r) {z : X → Points n} (h : Continuous z) :
    Moving (fun x => pack u (z x)) :=
  fun _ => ⟨n,u,z,h.continuousAt,EventuallyEq.rfl⟩

lemma moving_const (F : Config r) : Moving (fun _ : X => F) := by
  obtain ⟨n,u,x,rfl⟩ := represent F
  exact moving_pack u (z := fun _ => x) continuous_const

lemma Moving.comp (h : Moving P) {f : Y → X} (hf : Continuous f) : Moving (P ∘ f) := by
  intro y
  obtain ⟨n,u,z,hz,he⟩ := h (f y)
  exact ⟨n,u,z ∘ f,hz.comp hf.continuousAt,he.comp_tendsto hf.continuousAt⟩

lemma Moving.add (h : Moving P) (k : Moving Q) : Moving (fun x => P x + Q x) := by
  intro x
  obtain ⟨n,u,z,hz,he⟩ := h x
  obtain ⟨m,v,w,hw,hf⟩ := k x
  let D := Lists.Cut.atLength n m
  refine ⟨_,D.join u v,fun y => D.join (z y) (w y),
    (join_cont D).continuousAt.comp (hz.prodMk hw),?_⟩
  filter_upwards [he,hf] with y hy hy'
  rw [hy,hy',pack_join]

lemma Moving.change (h : Moving P) (f : Args r → Args r)
    {g : X → Four → Four} (hg : Continuous (uncurry g)) :
    Moving (fun y => Multi.change f (g y) (P y)) := by
  intro x
  obtain ⟨n,u,z,hz,he⟩ := h x
  refine ⟨n,f ∘ u,fun y => g y ∘ z y,continuousAt_pi.mpr ?_,?_⟩
  · intro i
    exact hg.continuousAt.comp (continuousAt_id.prodMk (continuousAt_pi.mp hz i))
  filter_upwards [he] with y hy
  rw [hy,change_pack]

lemma Moving.translate (h : Moving P) {v : X → Four} (hv : Continuous v) :
    Moving (fun y => Multi.translate (v y) (P y)) :=
  h.change id (g := fun y z => z+v y) (continuous_snd.add (hv.comp continuous_fst))

lemma Moving.delay (h : Moving P) (s : ℝ) : Moving (fun y => Multi.delay s (P y)) :=
  h.translate (v := fun _ => (s/2,0)) continuous_const

lemma Moving.theta (h : Moving P) : Moving (fun y => Multi.theta (P y)) := by
  refine h.change (Fields.T ∘ Fields.adj) (g := fun _ => Corr.rt) ?_
  change Continuous (fun p : X × Four => (-p.2.1,p.2.2))
  fun_prop

lemma Moving.rho (h : Moving P) (a : Axis) : Moving (fun y => Multi.rho a (P y)) := by
  refine h.change (Fields.X a ∘ Fields.adj) (g := fun _ => Corr.rx a) ?_
  change Continuous (fun p : X × Four => Corr.rx a p.2)
  simp only [Corr.rx,dot]
  fun_prop

lemma Moving.orient (h : Moving P) (a : Axis) :
    Moving (fun y => Multi.orient a (P y)) :=
  h.change _ (g := fun _ => Corr.quarter a) ((Pair.rotate a (π/2)).continuous.comp continuous_snd)

lemma Moving.pair (h : Moving P) (k : Moving Q) (s : ℝ) :
    Moving (fun y => Multi.pair s (P y) (Q y)) :=
  (h.delay s).theta.add (k.delay s)

lemma Moving.fixed (h : Moving P) (k : Moving Q) (a : Axis) :
    Moving (fun y => Multi.fixed a (P y) (Q y)) := h.add (k.rho a)

end SpinGap.Pilot.Multi

namespace SpinGap.Pilot.Wightman.Multiplet
open Profile Tube
open Multi
open Fields (Args turn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : Wightman.System d L} {n : ℕ}
    {Tag : Type} {r : Tag → ℕ} (M : Wightman.Multiplet W r)

variable {X : Type} [TopologicalSpace X] {P Q : X → Config r}

lemma moving_eval (hw : W.Fixed) (h : Moving P) (hp : ∀ x, Simple (P x)) :
    Continuous (fun x => M.evaluate (P x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨n,u,z,hz,he⟩ := h x
  have hx := hp x
  rw [he.eq_of_nhds,simple_pack] at hx
  apply ((M.schwinger_cont hw u hx).comp hz).congr
  filter_upwards [he] with y hy
  rw [hy,M.evaluate_pack hw]
  rfl

lemma moving_os (hw : W.Fixed) (h : Moving P) (hp : ∀ x, Upper (P x)) :
    Continuous (fun x => M.os (P x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨n,u,z,hz,he⟩ := h x
  have hx := hp x
  rw [he.eq_of_nhds] at hx
  apply ((M.os_cont hw u hx).comp hz).congr
  filter_upwards [he] with y hy
  rw [hy]
  rfl

variable {a : Axis}

lemma moving_left (hw : W.Fixed) (h : Moving P) (k : Moving Q)
    (hp : ∀ x, Corner a (P x)) (hq : ∀ x, Corner a (Q x))
    {s : ℝ} (hs : 0 ≤ s) :
    Continuous (fun x => M.left a s (P x) (Q x)) :=
  M.moving_os hw (((h.pair k s).rho a).orient a)
    (fun x => ((hp x).pair (hq x) hs).ahead.upper)

lemma moving_joint (hw : W.Fixed) (h : Moving P) (k : Moving Q)
    (hp : ∀ x, Corner a (P x)) (hq : ∀ x, Corner a (Q x)) :
    Continuous (fun x => M.joint a (P x) (Q x)) :=
  M.moving_os hw (h.fixed k a) (fun x => (hp x).fixed (hq x))

end SpinGap.Pilot.Wightman.Multiplet
