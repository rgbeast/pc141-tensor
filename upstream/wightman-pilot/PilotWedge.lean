module

public import PilotTube
public import TensorWightman.Tests

@[expose] public section

/-! Identification along spacelike boundary patches. The patch is
defined by |time| < |longitudinal component| and may have arbitrary
transverse separation. -/
open MeasureTheory Set Filter Topology Matrix
open scoped Real Matrix
noncomputable section
namespace SpinGap.Pilot.Tensor
open Profile Pairing Tube
variable {W : PairDist 1} {d : Axis}

export TensorWightman.QFT.Tensor (longitudinal)
def transverse (d : Axis) (v : Space3) : Space3 := v - longitudinal d v • d.e
def inside (d : Axis) (q : Four) := |q.1| < |longitudinal d q.2|
def wedge (d : Axis) := {v : H4 | inside d (coords.symm v)}
def sectionValue (W : PairDist 1) (d : Axis) (s : ℝ) (q : Four) :=
  chart W d (transverse d q.2) (longitudinal d q.2) (realPoint s q)

lemma long_cont (d : Axis) : Continuous (longitudinal d) := by unfold longitudinal dot; fun_prop
lemma perp_cont (d : Axis) : Continuous (transverse d) :=
  continuous_id.sub ((long_cont d).smul continuous_const)

lemma perp (d : Axis) (v : Space3) : dot d.e (transverse d v) = 0 := by
  rw [transverse,sub_eq_add_neg,dot_add',dot_neg'',dot_scale',d.unit,longitudinal]
  ring

lemma assemble (d : Axis) (v : Space3) :
    transverse d v + longitudinal d v • d.e = v := sub_add_cancel _ _

lemma inside_neg (d : Axis) (q : Four) : inside d (-q) ↔ inside d q := by
  simp only [inside,longitudinal,Prod.fst_neg,Prod.snd_neg,dot_neg'',abs_neg]

lemma open_wedge (d : Axis) : IsOpen (wedge d) := by
  have h : IsOpen {q : Four | inside d q} :=
    isOpen_lt continuous_fst.abs ((long_cont d).comp continuous_snd).abs
  exact h.preimage coords.symm.continuous

lemma event_cont (rev : Bool) : Continuous (event rev) := by
  cases rev
  · exact coords.symm.continuous
  · exact coords.symm.continuous.neg

lemma event_inside {v : H4} (hv : v ∈ wedge d) (rev : Bool) : inside d (event rev v) := by
  cases rev
  · exact hv
  · exact (inside_neg d _).mpr hv

lemma spacelike_of_inside {q : Four} (h : inside d q) : mink q q < 0 := by
  by_contra! h0
  let p : Four := (|q.1|,q.2)
  have hp : future p := by
    refine ⟨abs_nonneg _,?_⟩
    simpa only [p,mink,← pow_two,sq_abs] using! h0
  exact (not_lt_of_ge (component_le d hp)) h

lemma wedge_spacelike {v : H4} (h : v ∈ wedge d) : Spacelike v := spacelike_of_inside h

lemma section_tube (h : RealData d W) {q : Four} (hq : inside d q)
    {s : ℝ} (hs : 0 < s) :
    sectionValue W d s q = tube W q.2 (realPoint s q) := by
  have h' : |(realPoint s q).im| < |longitudinal d q.2| := by
    rw [realPoint_im,abs_neg]
    exact hq
  rw [sectionValue,chart_tube h (perp d q.2) ((realPoint_re s q).symm ▸ hs) h',assemble]

section Continuity
variable {X : Type} [TopologicalSpace X] {a : X}

lemma cont_act (M : Block) {K : X → Block}
    (hc : ∀ i j, ContinuousAt (fun x => K x i j) a) (i j : I2) :
    ContinuousAt (fun x => act M (K x) i j) a := by
  have h (l : I2) : ContinuousAt (fun x => (M * K x) i l) a := by
    simp only [Matrix.mul_apply,Fin.sum_univ_two]
    exact (continuousAt_const.mul (hc 0 l)).add (continuousAt_const.mul (hc 1 l))
  change ContinuousAt (fun x => ∑ k, (M * K x) i k * Mᵀ k j) a
  simp only [Fin.sum_univ_two]
  exact ((h 0).mul continuousAt_const).add ((h 1).mul continuousAt_const)

lemma stripe_cont (d : Axis) {u : X → Space3} {x : X → ℝ} {z : X → ℂ}
    (hu : Continuous u) (hx : Continuous x) (hz : Continuous z) :
    Continuous (fun a => stripe d (u a) (x a) (z a)) := by
  have hg : Continuous (fun a => gap d (u a) (x a) 0) :=
    continuous_pi fun _ => hx.prodMk (hu.add continuous_const)
  exact ((Cone.exponent 1).continuous.comp hg).add (hz.smul continuous_const)

lemma chart_cont (W : PairDist 1) (d : Axis) {u : X → Space3} {x : X → ℝ} {z : X → ℂ}
    (hu : Continuous u) (hx : Continuous x) (hz : Continuous z)
    (ha : |(z a).im| < |x a|) (i j : I2) :
    ContinuousAt (fun b => chart W d (u b) (x b) (z b) i j) a := by
  have hcont {y : X → ℝ} {w : X → ℂ} (hy : Continuous y) (hw : Continuous w)
      (he : |(w a).im| < y a) :
      ContinuousAt (fun b => act J (act wick (spatialRaw W d (u b) (y b) (w b))) i j) a := by
    apply cont_act
    apply cont_act
    intro k l
    have hm := stripe_interior d (u a) he
    have ht := (Residual.packet_cont hm).comp
      (f := fun b => stripe d (u b) (y b) (w b)) (stripe_cont d hu hy hw).continuousAt
    exact (W k l).continuous.continuousAt.comp ht
  rcases lt_or_gt_of_ne (abs_pos.mp ((abs_nonneg _).trans_lt ha)) with h|h
  · rw [abs_of_neg h] at ha
    apply (hcont hx.neg hz ha).congr
    filter_upwards [hx.continuousAt.eventually (gt_mem_nhds h)] with b hb
    simp only [chart,ite_eq_right (not_lt_of_ge (le_of_lt hb)),Pi.neg_apply]
  · rw [abs_of_pos h] at ha
    have he : |(-(z a)).im| < x a := by simpa using! ha
    apply (hcont hx hz.neg he).congr
    filter_upwards [hx.continuousAt.eventually (lt_mem_nhds h)] with b hb
    simp only [chart,ite_eq_left hb,Pi.neg_apply]

end Continuity
lemma section_cont (W : PairDist 1) (rev : Bool)
    {v : H4} (hv : v ∈ wedge d) (s : ℝ) (i j : I2) :
    ContinuousAt (fun a : ℝ × H4 => sectionValue W d a.1 (event rev a.2) i j) (s,v) := by
  have hq : Continuous (fun a : ℝ × H4 => event rev a.2) := (event_cont rev).comp continuous_snd
  have hc : Continuous (fun a : ℝ × H4 => realPoint a.1 (event rev a.2)) :=
    (Complex.continuous_ofReal.comp continuous_fst).sub
      ((Complex.continuous_ofReal.comp hq.fst).mul continuous_const)
  apply chart_cont W d ((perp_cont d).comp hq.snd) ((long_cont d).comp hq.snd) hc
  rw [realPoint_im,abs_neg]
  exact event_inside hv rev

/-- The transformed boundary coefficient tested on a spacelike patch. -/
theorem section_limit (h : RealData d W) (rev : Bool) (φ : SchwartzMap H4 ℂ)
    (hp : tsupport φ ⊆ wedge d) (i j : I2) :
    Tendsto (fun s : ℝ => ∫ v, φ v * sectionValue W d s (event rev v) i j)
      (𝓝[>] 0) (𝓝 ((wickFactor i * wickFactor j) * W i j (transform rev φ))) := by
  apply (weak_boundary h rev φ i j).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  apply integral_congr_ae
  filter_upwards with v
  by_cases hv : φ v = 0
  · simp [hv]
  · rw [section_tube h (event_inside (hp (subset_tsupport _ hv)) rev) hs]

end SpinGap.Pilot.Tensor
