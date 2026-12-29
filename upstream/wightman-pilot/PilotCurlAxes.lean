module

public import PilotDCurl

@[expose] public section

/-! Quarter-turn on the differentiated observable, including the
equal-time axis. This argument is local on punctured Euclidean space. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Curl
open Profile
open Tensor (I2 Block)
open Lie (e v)
open Stress (label idx block)
open Corr (down)
variable {q : Four} {τ : ℝ}

variable {W : Stress.Kernel}
def Q := Pair.rotate alongX (π/2)

lemma Qe : Q e = -axis1 := by
  apply Prod.ext <;>
    simp [Q,Pair.rotate_time,Pair.rotate_space,axis1,alongX,Tensor.longitudinal,v,Lie.dir,e,
      Pairing.dot]
lemma Qx : Q axis1 = e := by
  apply Prod.ext <;>
    simp [Q,Pair.rotate_time,Pair.rotate_space,axis1,alongX,Tensor.longitudinal,v,Lie.dir,e,
      Pairing.dot]

lemma chain (u : Four) (g : Four → ℂ) :
    dir u (g ∘ Q) q = dir (Q u) g (Q q) := by
  simp only [dir,comp_apply,map_add,_root_.map_smul]

lemma chain_two (u v : Four) (g : Four → ℂ) :
    second u v (g ∘ Q) q = second (Q u) (Q v) g (Q q) := by
  have h : dir v (g ∘ Q) = dir (Q v) g ∘ Q := funext fun _ => chain v g
  rw [second,h,chain]
  rfl

lemma dir_neg (u : Four) (g : Four → ℂ) : dir (-u) g q = -dir u g q := by
  simpa only [dir,neg_zero,neg_smul,smul_neg] using!
    deriv_comp_neg (fun t : ℝ => g (q + t • u)) 0

lemma neg_left (u v : Four) (g : Four → ℂ) :
    second (-u) v g q = -second u v g q := dir_neg _ _

lemma neg_right (u v : Four) (g : Four → ℂ) :
    second u (-v) g q = -second u v g q := by
  have h : dir (-v) g = fun x => -dir v g x := funext fun _ => dir_neg v g
  rw [second,h,dir,deriv.fun_neg]
  rfl

lemma neg_entry (u v : Four) (g : Four → ℂ) :
    second u v (fun p => -g p) q = -second u v g q := by
  simp only [second,dir,deriv.fun_neg]

theorem rotated (h : Fields.Inputs W) (hq : q ≠ 0) :
    observable W (Q q) = observable W q := by
  have he := isClosed_singleton.isOpen_compl.mem_nhds (show q ∈ ({0} : Set Four)ᶜ from hq)
  have h11 : entry W 1 1 ∘ Q =ᶠ[𝓝 q] entry W 0 0 := by
    filter_upwards [he] with p hp
    simp only [entry,comp_apply,Q,Stress.quarter h (show p ≠ 0 from hp)]
    rfl
  have h00 : entry W 0 0 ∘ Q =ᶠ[𝓝 q] entry W 1 1 := by
    filter_upwards [he] with p hp
    simp only [entry,comp_apply,Q,Stress.quarter h (show p ≠ 0 from hp)]
    rfl
  have h10 : entry W 1 0 ∘ Q =ᶠ[𝓝 q] fun p => -entry W 0 1 p := by
    filter_upwards [he] with p hp
    simp only [entry,comp_apply,Q,Stress.quarter h (show p ≠ 0 from hp)]
    rfl
  have h01 : entry W 0 1 ∘ Q =ᶠ[𝓝 q] fun p => -entry W 1 0 p := by
    filter_upwards [he] with p hp
    simp only [entry,comp_apply,Q,Stress.quarter h (show p ≠ 0 from hp)]
    rfl
  have a := local_second axis1 axis1 h11
  have b := local_second axis1 e h10
  have c := local_second e axis1 h01
  have d := local_second e e h00
  simp only [chain_two,Qx,Qe,neg_entry,neg_left,neg_right,neg_neg,neg_inj] at a b c d
  rw [observable,observable,a,b,c,d]
  ring

def space (r : ℝ) : Four := (0,r,0,0)
lemma Q_space (r : ℝ) : Q (space r) = (r,0) := by
  ext <;> simp [Q,space,Pair.rotate_time,Pair.rotate_space,Tensor.longitudinal,alongX,Pairing.dot]

lemma space_ne {r : ℝ} (hr : 0 < r) : space r ≠ 0 :=
  fun h => hr.ne' (congrArg (fun q : Four => q.2.1) h)

variable {g f : ℝ → ℝ} {d : ℝ}
lemma shift_exp {r : ℝ} (h : ∀ᶠ t in atTop, f (t+r) = g t) (hf : Exponential f d) :
    Exponential g d := by
  obtain ⟨c,hc,he⟩ := hf
  refine ⟨c * Real.exp (-(r*d)),by positivity,?_⟩
  filter_upwards [h,(tendsto_atTop_add_const_right atTop r tendsto_id).eventually he]
    with t ht hu
  rw [← ht,mul_assoc,← Real.exp_add,show -(r*d) + -(t*d) = -((t+r)*d) by ring]
  exact hu

lemma exp_iff (h : ∀ t, 0 ≤ t → f (t+2) = g t) : Exponential f d ↔ Exponential g d := by
  refine ⟨shift_exp (r := 2) ?_,?_⟩
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact h t ht
  · apply shift_exp (r := -2)
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
    simpa only [neg_add_cancel_right] using! (h (t + -2) (by linarith)).symm

lemma limit (h : ∀ t, 0 ≤ t → f (t+2) = g t) (hg : Sharp g d) :
    Tendsto (fun r => - Real.log (f r) / r) atTop (𝓝 d) := by
  have ht : Tendsto (fun r : ℝ => r + -2) atTop atTop :=
    tendsto_atTop_add_const_right atTop _ tendsto_id
  have hs := hg.limit.comp ht
  have hr : Tendsto (fun r : ℝ => 1 - 2/r) atTop (𝓝 1) := by
    simpa using! (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_const_nhds (x := (2:ℝ))).div_atTop (tendsto_id (x := atTop)))
  rw [← mul_one d]
  apply (hs.mul hr).congr'
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with r hr
  rw [comp_apply,← h (r + -2) (by linarith),neg_add_cancel_right]
  have hn : r + -2 ≠ 0 := by linarith
  have hne : r ≠ 0 := by linarith
  field_simp
  ring

open Stress (kernel System fromOperators)
open Full (shear sigma)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {s : Spectral E} (O : System s)
    (h : O.Tensorial) (hs : Stress.symmetric O) (hc : Stress.conserved O)
def spatial (r : ℝ) := ‖observable (kernel O) (space r)‖
def temporal (r : ℝ) := ‖observable (kernel O) (r,0)‖

include h in
theorem axes (hτ : 0 < τ) : spatial O τ = temporal O τ := by
  have he := rotated (O.inputs h) (space_ne hτ)
  rw [Q_space] at he
  exact congrArg norm he.symm

lemma time_shift (τ : ℝ) (hτ : 0 ≤ τ) :
    temporal O (τ+2) = (fromOperators O h hs hc).R.correlator (shear O) τ :=
  congrArg norm (identification O h hs hc hτ)

lemma space_shift (τ : ℝ) (hτ : 0 ≤ τ) :
    spatial O (τ+2) = (fromOperators O h hs hc).R.correlator (shear O) τ := by
  rw [axes O h (by linarith : 0 < τ+2),time_shift O h hs hc τ hτ]

theorem rate (hn : shear O ≠ 0) :
    Tendsto (fun r => - Real.log (spatial O r) / r) atTop
      (𝓝 (fromOperators O h hs hc).R.spinEdge) :=
  limit (space_shift O h hs hc) (Full.sharp O h hs hc hn)

include h hs hc in
/-- Exact identification of the threshold, with no Ward data and no
assumption of a mass-shell decomposition. An atom at d is allowed. -/
theorem criterion (hd : 0 < d) :
    Exponential (spatial O) d ↔
      sigma O {q | 0 < Polarization.mass2 (KL.lower q) ∧ Polarization.mass2 (KL.lower q) < d^2} = 0 :=
  (exp_iff (space_shift O h hs hc)).trans
    ((Full.exact_rate O h hs hc hd.le).trans (Full.threshold O h hs hc hd))

include h hs hc in
theorem projections (hd : 0 < d) :
    Exponential (spatial O) d ↔
      s.P.P {q | 0 < Polarization.mass2 (KL.lower q) ∧ Polarization.mass2 (KL.lower q) < d^2}
        (shear O) = 0 :=
  (criterion O h hs hc hd).trans (Full.single O h hs hc
    ((measurableSet_lt measurable_const KL.invariant_continuous.measurable).inter
      (measurableSet_lt KL.invariant_continuous.measurable measurable_const)))

include h in
theorem equivalent :
    Exponential (temporal O) d ↔ Exponential (spatial O) d := by
  unfold Exponential
  refine exists_congr fun c => and_congr_right fun _ => eventually_congr ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [axes O h hr]

/-- Only this last step depends on the outstanding many-field data. -/
theorem gap (w : (fromOperators O h hs hc).Remaining) {H : E →ₗ.[ℂ] E}
    (hh : Generator.Generates s.A H) (hd : 0 < d) (hx : Exponential (spatial O) d) :
    IsSelfAdjoint H ∧ H.IsClosed ∧ Dense (H.domain : Set E) ∧
    s.P.P (Prod.fst ⁻¹' Ioo 0 (d/2)) = 0 ∧
    (∀ z ∈ reducedSpectrum H s.o, z.im = 0 ∧ d/2 ≤ z.re) :=
  Full.gap O h hs hc w hh hd ((criterion O h hs hc hd).mp hx)

end SpinGap.Pilot.Curl
