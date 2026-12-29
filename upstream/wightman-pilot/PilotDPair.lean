module

public import PilotSignal

@[expose] public section

/-! Real directional derivatives of the ordered Schwinger section
are obtained by multiplying the tempered momentum functional. -/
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

open Residual
def axis1 := v 0
def dir (u : Four) (g : Four → ℂ) (q : Four) := deriv (fun t : ℝ => g (q + t • u)) 0
def form (u : Four) := Cone.exponent 1 (Pair.single u)
def sectionOf (W : Dist 1) (q : Four) := value W (Pair.single q)

lemma along (u q : Four) (r : ℝ) :
    form (q + r • u) = line (form q) (form u) r := by
  change Cone.exponent 1 (Pair.singletonCLM (q + r • u)) =
    line (Cone.exponent 1 (Pair.singletonCLM q)) (Cone.exponent 1 (Pair.singletonCLM u)) r
  rw [map_add,_root_.map_smul,map_add,_root_.map_smul,line]
  apply ContinuousLinearMap.ext
  intro p
  simp only [add_apply,smul_apply,Complex.coe_smul]

lemma derivative (W : Dist 1) (u : Four) (hq : 0 < q.1) :
    dir u (sectionOf W) q = sectionOf (Joint.partialD (form u) W) q := by
  have hz : (↑(0 : ℝ) : ℂ) ∈ domain (Cone.cone 1) (form q) (form u) := by
    rw [domain,mem_preimage,← along,zero_smul,add_zero]
    exact Cone.damping (y := Pair.single q) (fun _ => hq)
  have hd := (line_analytic W _ hz).differentiableAt.hasDerivAt.comp_ofReal.deriv
  rw [Joint.line_deriv W hz] at hd
  have hline (p : Four) : sectionOf W p = W (packet (Cone.cone 1) (form p)) := rfl
  simp only [dir,hline,along]
  rw [hd,← along,zero_smul,add_zero]
  rfl

lemma local_dir {g h : Four → ℂ} (u : Four) (he : g =ᶠ[𝓝 q] h) :
    dir u g q = dir u h q := by
  have ht : Tendsto (fun r : ℝ => q + r • u) (𝓝 0) (𝓝 q) := by
    simpa only [zero_smul,add_zero] using!
      (show Continuous (fun r : ℝ => q + r • u) by fun_prop).tendsto 0
  exact (he.comp_tendsto ht).deriv_eq

def second (u v : Four) (g : Four → ℂ) := dir u (dir v g)

lemma local_second {g h : Four → ℂ} (u v : Four) (he : g =ᶠ[𝓝 q] h) :
    second u v g q = second u v h q := by
  apply local_dir
  filter_upwards [eventually_eventually_nhds.mpr he] with y hy
  exact local_dir _ hy

lemma second_section (W : Dist 1) (u v : Four) (hq : 0 < q.1) :
    second u v (sectionOf W) q =
      W (Joint.mult (form v) (Joint.mult (form u) (Corr.oneTest q))) := by
  have he : dir v (sectionOf W) =ᶠ[𝓝 q] sectionOf (Joint.partialD (form v) W) := by
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hq)] with y hy
    exact derivative W _ hy
  rw [second,local_dir u he,derivative _ _ hq]
  rfl

lemma second_scale (u v : Four) (c : ℂ) (g : Four → ℂ) :
    second u v (fun x => c * g x) q = c * second u v g q := by
  simp only [second,dir,deriv_const_mul_field]

def phase (i : I2) : ℂ := Tensor.wickFactor i

lemma wick (W : Stress.Kernel) (i j : I2) (hq : 0 < q.1) :
    block W q i j = (phase i * phase j) * sectionOf (W (idx i) (idx j)) q := by
  rw [Stress.ordered W hq]
  exact Tensor.wick_entry (Stress.raw W q) i j

def test (u v q : Four) := Joint.mult (form v) (Joint.mult (form u) (Corr.oneTest q))
def entry (W : Stress.Kernel) (i j : I2) (q : Four) := block W q i j

lemma entry_second (W : Stress.Kernel) (i j : I2) (u v : Four) (hq : 0 < q.1) :
    second u v (entry W i j) q =
      (phase i * phase j) * W (idx i) (idx j) (test u v q) := by
  have he : entry W i j =ᶠ[𝓝 q]
      fun p => (phase i * phase j) * sectionOf (W (idx i) (idx j)) p := by
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hq)] with y hy
    exact wick _ _ _ hy
  rw [local_second u v he,second_scale,second_section _ _ _ hq]
  rfl

lemma form_e (p : Four) : form e (down p) = -(p.1 : ℂ) := by
  apply Complex.ext <;>
    simp [form,Cone.exponent_re,Cone.exponent_im,Cone.temporal,Cone.positional,
      Pair.single,Corr.down_apply,e,Pairing.dot]

lemma form_axis (p : Four) :
    form axis1 (down p) = Complex.I * ↑(KL.lower p 1) := by
  apply Complex.ext <;>
    simp [form,Cone.exponent_re,Cone.exponent_im,Cone.temporal,Cone.positional,
      Pair.single,Corr.down_apply,axis1,v,Lie.dir,Pairing.dot,KL.lower]

lemma time_value (p : Four) (τ : ℝ) :
    form (τ,0) (down p) = ↑(-(τ*p.1)) := by
  apply Complex.ext <;>
    simp [form,Cone.exponent_re,Cone.exponent_im,Cone.temporal,Cone.positional,
      Pair.single,Corr.down_apply,Pairing.dot]

lemma on_time (hτ : 0 < τ) {p : Four} (hp : p ∈ cone) :
    Corr.oneTest (τ,0) (down p) = ↑(Real.exp (-(τ*p.1))) := by
  rw [Corr.one_value (x := (τ,0)) hτ hp,Complex.ofReal_exp]
  exact congrArg Complex.exp (time_value _ _)

/-- Euclidean curl in the first two directions on both insertions.
The definition uses derivatives of the section at separated points only. -/
def observable (W : Stress.Kernel) (q : Four) :=
  second e e (entry W 1 1) q - second e axis1 (entry W 1 0) q -
    second axis1 e (entry W 0 1) q + second axis1 axis1 (entry W 0 0) q

lemma obs_section (W : Stress.Kernel) (hq : 0 < q.1) :
    observable W q =
      W (label 1 2) (label 1 2) (test e e q) -
      Complex.I * W (label 1 2) (label 0 2) (test e axis1 q) -
      Complex.I * W (label 0 2) (label 1 2) (test axis1 e q) -
      W (label 0 2) (label 0 2) (test axis1 axis1 q) := by
  simp only [observable,entry_second _ _ _ _ _ hq]
  have h0 : idx 0 = label 0 2 := rfl
  have h1 : idx 1 = label 1 2 := rfl
  simp [phase,Tensor.wickFactor,h0,h1,sub_eq_add_neg]

end SpinGap.Pilot.Curl
