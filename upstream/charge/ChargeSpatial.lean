module

public import ChargeSymbol

@[expose] public section

open scoped ContDiff

/-! Spatial integration by parts inside the two open half-strips. -/
open MeasureTheory Set Filter Topology Function
open scoped Real InnerProductSpace
noncomputable section
namespace SpinGap.Pilot.ChargeBoundary
open Profile Tube Residual Tensor
variable {n : ℕ} {i : Fin n} {before : Bool} {y : Points n} {z : ℂ} {r : ℝ}

def atSpace (i : Fin n) (before : Bool) (y : Points n) (z : ℂ) (x : Space3) :=
  full i before (Cone.exponent n y) (depth before z) (coords (z.re,x))

def densityAt (W : Dist (n+1)) (i : Fin n) (before : Bool) (y : Points n) (z : ℂ) (x : Space3) :=
  W (packet (Cone.cone (n+1)) (atSpace i before y z x))

lemma space_line (i : Fin n) (before : Bool) (y : Points n) (z : ℂ) (x : Space3)
    (k : Fin 3) (t : ℝ) :
    atSpace i before y z (x + t • Lie.dir k) =
      line (atSpace i before y z x) (jet i before k.succ) (t:ℂ) := by
  have hu : Null.U k.succ = (0,Lie.dir k) := by fin_cases k <;> rfl
  have he : (z.re,x + t • Lie.dir k) = (z.re,x) + t • Null.U k.succ := by
    rw [hu]
    ext <;> simp
  ext1 p
  simp only [atSpace,he,map_add,_root_.map_smul,jet,full,short,Residual.line,
    ContinuousLinearMap.comp_apply,add_apply,thermal,Complex.ofReal_zero,
    zero_mul,zero_add,zero_apply,smul_apply,
    Complex.real_smul,smul_eq_mul]
  ring

lemma GoodWidth.density_cont (h : GoodWidth i y r) (hz : depth before z ∈ Ioo (0:ℝ) r)
    (W : Dist (n+1)) : Continuous (densityAt W i before y z) := by
  have ht (x) : line (base i before (Cone.exponent n y) x) (slope i before) z ∈
      Residual.interior (Cone.cone (n+1)) := by
    rw [← full_line]
    exact extract_interior i.succ (h before _ hz _)
  unfold densityAt
  simpa only [atSpace,full_line] using! line_section (base_cont i before _) W ht

lemma GoodWidth.spatial_deriv (h : GoodWidth i y r) (hz : depth before z ∈ Ioo (0:ℝ) r)
    (W : Dist (n+1)) (k : Fin 3) (x : Space3) :
    HasLineDerivAt ℝ (densityAt W i before y z)
      (densityAt (Joint.partialD (jet i before k.succ) W) i before y z x) x (Lie.dir k) := by
  have hu : (↑(0:ℝ) : ℂ) ∈ Residual.domain (Cone.cone (n+1))
      (atSpace i before y z x) (jet i before k.succ) := by
    rw [Residual.domain,mem_preimage,Residual.line,Complex.ofReal_zero,_root_.zero_smul ℂ (jet i before k.succ),add_zero]
    exact extract_interior i.succ (h before _ hz _)
  have hd := (line_analytic W _ hu).differentiableAt.hasDerivAt.comp_ofReal
  rw [Joint.line_deriv W hu,Residual.line,Complex.ofReal_zero,_root_.zero_smul ℂ (jet i before k.succ),add_zero] at hd
  simp only [HasLineDerivAt,densityAt,space_line]
  exact hd

def gradient (b : Space3 → ℝ) (k : Fin 3) (x : Space3) := fderiv ℝ b x (Lie.dir k)

lemma gradient_cont {b : Space3 → ℝ} (hb : ContDiff ℝ ∞ b) (k : Fin 3) :
    Continuous (gradient b k) :=
  (hb.continuous_fderiv (by simp)).clm_apply continuous_const

lemma gradient_compact {b : Space3 → ℝ} (hk : HasCompactSupport b) (k : Fin 3) :
    HasCompactSupport (gradient b k) := by
  apply HasCompactSupport.of_support_subset_isCompact hk
  intro x hx
  by_contra hn
  exact hx (by rw [gradient,fderiv_of_notMem_tsupport ℝ hn,zero_apply])

lemma GoodWidth.parts (h : GoodWidth i y r) (hz : depth before z ∈ Ioo (0:ℝ) r)
    (W : Dist (n+1)) (k : Fin 3) {b : Space3 → ℝ} (hb : ContDiff ℝ ∞ b)
    (hk : HasCompactSupport b) :
    (∫ x, b x • densityAt (Joint.partialD (jet i before k.succ) W) i before y z x) =
      -∫ x, gradient b k x • densityAt W i before y z x := by
  have hi (a : Space3 → ℝ) (ha : Continuous a) (hc : HasCompactSupport a) (V : Dist (n+1)) :
      Integrable (fun x => a x • densityAt V i before y z x) :=
    (ha.smul (h.density_cont hz V)).integrable_of_hasCompactSupport hc.smul_right
  let : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  let : (volume : Measure Space3).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure (ℝ × ℝ))
  exact integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)) (v := Lie.dir k)
    (f := b) (f' := gradient b k) (g := densityAt W i before y z)
    (g' := densityAt (Joint.partialD (jet i before k.succ) W) i before y z)
    (hi _ (gradient_cont hb k) (gradient_compact hk k) W)
    (hi b hb.continuous hk _) (hi b hb.continuous hk W)
    (fun x _ => (hb.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt _) (fun x _ => h.spatial_deriv hz W k x)

end SpinGap.Pilot.ChargeBoundary
