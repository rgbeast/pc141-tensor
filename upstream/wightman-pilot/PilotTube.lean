module

public import PilotBoundary
public import PilotCharts
public import TensorWightman.Tests

@[expose] public section

/-! The horizontal strip agrees with the forward tube. Its real-time
boundary is recovered on position tests in the Fourier convention of
the gap paper. Time is the first coordinate. -/
open MeasureTheory Set Filter Topology Matrix
open scoped Real Matrix ComplexConjugate FourierTransform RealInnerProductSpace
noncomputable section
namespace SpinGap.Pilot.Tensor
open Profile Pairing Tube

export TensorWightman.QFT.Tensor (P1)

/-- Clock form and spatial phase. -/
def clock : Residual.Form P1 := Cone.exponent 1 (fun _ => (1,0))
def pos (v : Space3) : Residual.Form P1 := Cone.exponent 1 (fun _ => (0,v))
def tubeForm (v : Space3) (z : ℂ) := Residual.line (pos v) clock z

def tubeRaw (W : PairDist 1) (v : Space3) (z : ℂ) : Block :=
  read W (Residual.packet (Cone.cone 1) (tubeForm v z))
def tube (W : PairDist 1) (v : Space3) (z : ℂ) : Block :=
  act wick (tubeRaw W v z)

lemma clock_apply (p : P1) : clock p = -(↑(p 0).1 : ℂ) := by
  apply Complex.ext <;>
    simp [clock,Cone.exponent_re,Cone.exponent_im,Cone.temporal,Cone.positional,dot]

lemma pos_apply (v : Space3) (p : P1) : pos v p = ↑(dot v (p 0).2) * Complex.I := by
  apply Complex.ext <;>
    simp [pos,Cone.exponent_re,Cone.exponent_im,Cone.temporal,Cone.positional]

lemma clock_interior : clock ∈ Residual.interior (Cone.cone 1) :=
  Cone.damping (fun _ => zero_lt_one)

lemma tube_interior (v : Space3) {z : ℂ} (hz : 0 < z.re) :
    tubeForm v z ∈ Residual.interior (Cone.cone 1) := by
  obtain ⟨c,hc,h⟩ := Boundary.scale_interior clock_interior hz
  refine ⟨c,hc,fun p hp => ?_⟩
  simpa [tubeForm,Residual.line,pos_apply,clock_apply,Complex.real_smul] using! h p hp

lemma tube_analytic (W : PairDist 1) (v : Space3) (i j : I2) :
    AnalyticOnNhd ℂ (fun z => tube W v z i j) {z : ℂ | 0 < z.re} := by
  intro z hz
  apply analytic_act
  exact fun k l => Residual.line_analytic (W k l) z (tube_interior v hz)

lemma tube_real (W : PairDist 1) (d : Axis) (u : Space3) (t x : ℝ) :
    tube W (u + x • d.e) t = time W d u t x := by
  have he : tubeForm (u + x • d.e) t = Cone.exponent 1 (gap d u t x) := by
    rw [tubeForm,pos,clock,← Cone.affine]
    congr 1
    funext _
    simp [gap]
  simp only [tube,tubeRaw,he]
  rfl

variable {d : Axis} {u : Space3} {x : ℝ} {W : PairDist 1}

theorem chart_tube (h : RealData d W) (hu : dot d.e u = 0)
    {z : ℂ} (hz : 0 < z.re) (hs : |z.im| < |x|) :
    chart W d u x z = tube W (u + x • d.e) z := by
  let H := {z : ℂ | 0 < z.re}
  have hx := abs_pos.mp ((abs_nonneg z.im).trans_lt hs)
  have h1 : (1:ℂ) ∈ strip x ∩ H := by
    simp [H,strip,abs_pos.mpr hx]
  have hc : Convex ℝ H := (convex_Ioi (0:ℝ)).linear_preimage Complex.reLm
  apply Matrix.ext
  intro i j
  have ha : AnalyticOnNhd ℂ (fun z => chart W d u x z i j) (strip x ∩ H) :=
    fun w hw => chart_analytic W d u x i j w hw.1
  have hb : AnalyticOnNhd ℂ (fun z => tube W (u+x • d.e) z i j) (strip x ∩ H) :=
    fun w hw => tube_analytic W _ i j w hw.2
  apply positive_identity ((strip_convex x).inter hc).isPreconnected h1 ha hb _ (show z ∈ _
    from ⟨hs,hz⟩)
  intro t ht
  rw [tube_real,(chart_bridge h hu hx).2.1 _ ht]
export TensorWightman.QFT.Tensor (only scaleFreq frequency event event_inner)

def realPoint (s : ℝ) (q : Four) : ℂ := ↑s - ↑q.1 * Complex.I

lemma realPoint_re (s : ℝ) (q : Four) : (realPoint s q).re = s := by simp [realPoint]
lemma realPoint_im (s : ℝ) (q : Four) : (realPoint s q).im = -q.1 := by simp [realPoint]

lemma tube_realForm (s : ℝ) (rev : Bool) (v : H4) :
    tubeForm (event rev v).2 (realPoint s (event rev v)) =
      s • clock + Residual.waves (frequency rev) v := by
  ext1 p
  simp only [tubeForm,Residual.line,_root_.add_apply,
    _root_.smul_apply,clock_apply,pos_apply,Residual.waves_apply,
    event_inner,realPoint,smul_eq_mul,Complex.real_smul]
  push_cast
  ring

export TensorWightman.QFT.Tensor (transform transform_apply)

def wickFactor (i : I2) : ℂ := if i = 0 then Complex.I else 1

lemma wick_entry (K : Block) (i j : I2) :
    act wick K i j = (wickFactor i * wickFactor j) * K i j := by
  simp only [act,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [wick,wickFactor] <;> ring_nf
  rw [Complex.I_sq,neg_one_mul]
export TensorWightman.QFT.Tensor (Spacelike)

def Local (W : PairDist 1) : Prop :=
  ∀ φ : SchwartzMap H4 ℂ, (∀ v ∈ tsupport φ, Spacelike v) →
    read W (transform false φ) = (read W (transform true φ))ᵀ

/-- Wick factors are symmetric under exchange, including the mixed block. -/
theorem weak_boundary (h : RealData d W) (rev : Bool) (φ : SchwartzMap H4 ℂ) (i j : I2) :
    Tendsto (fun s : ℝ => ∫ v, φ v *
      tube W (event rev v).2 (realPoint s (event rev v)) i j)
      (𝓝[>] 0) (𝓝 ((wickFactor i * wickFactor j) * W i j (transform rev φ))) := by
  have hc : Carriers.OnCompact (Cone.cone 1) (W i j) :=
    fun f hf hz => h.support i j f hf (fun p hp => hz p (causal_sub 1 hp))
  have ht := Boundary.weak_limit volume φ clock_interior (Residual.waves_re (frequency rev))
    (transform_apply rev φ) (W i j) hc (Cone.cone_closed 1)
  apply (ht.const_mul (wickFactor i * wickFactor j)).congr'
  filter_upwards with s
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  rw [tube,wick_entry,tubeRaw,tube_realForm,mul_left_comm]
  rfl

end SpinGap.Pilot.Tensor
