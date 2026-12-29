module

public import CausalHolomorphic

@[expose] public section

/-! The real orbit fixes the integral by a change of variables.
The identity theorem propagates this equality throughout the wedge. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Causal
open Profile Last Last.Bochner
open Shell Fock Reconstruction
open Corr (SpaceTest)
open Flux (Ix)
open Complex (I)
open Pairing (dot)
open FreeScalar (energy)
open Covariance (four)
variable {m s t r a b : ℝ} {d : Axis} {k : Space3} {z : ℂ} {x : H4}

def dilation (d : Axis) (w : ℝ) := (Frame.boostAt (d.param (-Real.log w))).lin

lemma coordinates (m : ℝ) (d : Axis) (k : Space3) {w : ℝ} (hw : 0 < w) :
    plus m d (Covariance.rotate m (dilation d w) k) = w * plus m d k ∧
    minus m d (Covariance.rotate m (dilation d w) k) = w⁻¹ * minus m d k := by
  have h := Covariance.four_rotate m (dilation d w) k
  rw [dilation,Covariance.linear_boost] at h
  have ht := congrArg Prod.fst h
  have hx := congrArg (fun q : Four => dot d.e q.2) h
  simp only [four,d.boost_time,d.boost_space,dot_add',dot_neg'',dot_scale',d.unit,
    Real.cosh_eq,Real.sinh_eq,neg_neg,Real.exp_neg,Real.exp_log hw] at ht hx
  simp only [plus,minus,dilation,ht]
  constructor
  · linear_combination -hx / 2
  · linear_combination hx / 2

theorem real_path (hm : 0 < m) (d : Axis) (A B : ℂ) (w : ℝ) (hw : 0 < w) :
    path m d A B (↑w) = path m d A B 1 := by
  simp only [path,inv_one,mul_one]
  rw [← Covariance.integral_rotate hm (dilation d w) (kernel m d A B)]
  apply integral_congr_ae
  filter_upwards with k
  obtain ⟨hp,hn⟩ := coordinates m d k hw
  simp only [kernel,linear,hp,hn,Complex.ofReal_mul,Complex.ofReal_inv,mul_assoc]

theorem constant_path (hm : 0 < m) (d : Axis) {A B : ℂ} (h1 : (1:ℂ) ∈ wedge A B)
    (hz : z ∈ wedge A B) : path m d A B z = path m d A B 1 :=
  Tensor.positive_identity (wedge_convex A B).isPreconnected h1
    (path_analytic m d A B) (analyticOnNhd_const (v := path m d A B 1))
    (real_path hm d A B) hz

end SpinGap.Pilot.Causal
