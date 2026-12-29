module

public import PilotFields
public import TensorWightman.Tests

@[expose] public section

/-! Real Euclidean germs. Every affine line in the space of gaps
has a real analytic restriction near each separated pair. The axes
used to prove this assertion are fixed on each neighborhood. -/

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

export TensorWightman.QFT.Pair (single rotate rotate_time)

lemma rotate_single (d : Axis) (θ : ℝ) (q : Four) :
    single (rotate d θ q) = d.rotate (single q) θ := rfl

export TensorWightman.QFT.Pair (rotate_space rotate_long rotate_add rotate_zero)

lemma rotate_ne (d : Axis) (θ : ℝ) (hq : q ≠ 0) : rotate d θ q ≠ 0 := by
  intro he
  have e := congrArg (rotate d (-θ)) he
  rw [rotate_add,neg_add_cancel,rotate_zero,map_zero] at e
  exact hq e

def E (W : Kernel ι) (R : Rep ι) (q : Four) (i j : ι) :=
  continued W R q.2 q.1 i j

lemma single_mem (hq : q ≠ 0) : (q.1:ℂ) ∈ slit q.2 :=
  euclidean_mem (not_and_or.mp (fun h => hq (Prod.ext h.1 h.2)))

lemma E_swap (h : Data W R) (hq : q ≠ 0) (i j : ι) : E W R q i j = E W R (-q) j i := by
  simpa only [E,Prod.snd_neg,Prod.fst_neg,Complex.ofReal_neg] using! swap h (single_mem hq) i j

lemma E_time (W : Kernel ι) (R : Rep ι) (hq : 0 < q.1) (i j : ι) :
    E W R q i j = value (W i j) (single q) := by
  have hq' : 0 < (q.1:ℂ).re := hq
  rw [E,from_north _ _ _ hq']
  have he : gap alongX q.2 q.1 0 = single q := by funext _; simp [gap,single]
  simpa only [zero_smul,add_zero,he] using! north_real W alongX q.2 q.1 0 i j

lemma E_space (h : Data W R) (hd : 0 < longitudinal d q.2) (i j : ι) :
    E W R q i j = value (W (R d (-(π/2 * Complex.I)) i) (R d (-(π/2 * Complex.I)) j))
      (single (rotate d (π/2) q)) := by
  have hs : (q.1:ℂ) ∈ strip (longitudinal d q.2) := by simp [strip,abs_pos.mpr hd.ne']
  have he : single q = gap d (transverse d q.2) q.1 (longitudinal d q.2) := by
    funext _
    simp [single,gap,assemble]
  rw [E,from_patch h hs,patch]
  simp only [ite_eq_left hd,← Complex.ofReal_neg,rotated_real h hd,rotate_single,he,
    gap_rotation (perp _ _),Real.cos_pi_div_two,Real.sin_pi_div_two,zero_mul,one_mul,zero_add,
    zero_sub,Complex.ofReal_div,Complex.ofReal_ofNat]

lemma line_value (W : Dist 1) (a b : Four) {s : ℝ} (hs : 0 < (a + s • b).1) :
    AnalyticAt ℝ (fun x : ℝ => value W (single (a + x • b))) s := by
  let L := Cone.exponent 1 (single a)
  let M := Cone.exponent 1 (single b)
  have he (x : ℝ) : Cone.exponent 1 (single (a + x • b)) = Residual.line L M x :=
    Cone.affine (single a) (single b) x
  have hi : Residual.line L M s ∈ Residual.interior (Cone.cone 1) := by
    rw [← he]
    exact Cone.damping (fun _ => hs)
  have hh : AnalyticAt ℂ (fun z => W (Residual.packet (Cone.cone 1) (Residual.line L M z)))
      (Complex.ofRealCLM s) := Residual.line_analytic W _ hi
  simp only [value,euclideanTest,he]
  exact (hh.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt s)

lemma line_E (h : Data W R) (a b : Four) {s : ℝ} (hs : a + s • b ≠ 0) (i j : ι) :
    AnalyticAt ℝ (fun x : ℝ => E W R (a + x • b) i j) s := by
  have hc : Continuous (fun x : ℝ => a + x • b) :=
    continuous_const.add (continuous_id.smul continuous_const)
  rcases lt_trichotomy 0 (a + s • b).1 with hp|he|hn
  · apply (line_value (W i j) a b hp).congr
    filter_upwards [hc.fst.continuousAt.eventually (lt_mem_nhds hp)] with x hx
    exact (E_time W R hx i j).symm
  · let d := radial (a + s • b).2
    have hv : (a + s • b).2 ≠ 0 := fun e => hs (Prod.ext he.symm e)
    have hd : 0 < longitudinal d (a + s • b).2 := by
      exact (radial_axis _).symm ▸ radius_pos hv
    let D := rotate d (π/2)
    let A := R d (-((π:ℂ)/2 * Complex.I))
    have ht : 0 < (D a + s • D b).1 := by
      rw [← map_smul,← map_add]
      simpa only [D,rotate_time,Real.cos_pi_div_two,Real.sin_pi_div_two,zero_mul,
        one_mul,zero_add] using! hd
    apply (line_value (W (A i) (A j)) (D a) (D b) ht).congr
    filter_upwards [((long_cont d).comp hc.snd).continuousAt.eventually (lt_mem_nhds hd)]
      with x hx
    rw [← map_smul,← map_add]
    exact (E_space h hx i j).symm
  · have ht : 0 < (-a + s • -b).1 := by
      rw [smul_neg,← neg_add,Prod.fst_neg]
      exact neg_pos.mpr hn
    apply (line_value (W j i) (-a) (-b) ht).congr
    filter_upwards [hc.fst.continuousAt.eventually (gt_mem_nhds hn)] with x hx
    have h₀ : a + x • b ≠ 0 := fun e => hx.ne (congrArg Prod.fst e)
    have h₁ : 0 < (-(a + x • b)).1 := neg_pos.mpr hx
    rw [smul_neg,← neg_add,E_swap h h₀ i j,E_time W R h₁]

end SpinGap.Pilot.Pair
