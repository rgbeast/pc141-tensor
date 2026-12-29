module

public import CovarianceMeasure
public import TensorWightman.SpectralCovariance

@[expose] public section

/-! The mass-shell action is dual to the geometric action on tests.
Only the homogeneous part is needed here. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Covariance
open Profile Last Last.Bochner
open Shell Fock Reconstruction
open Corr (SpaceTest)
open Flux (Ix)
variable {n : ℕ} {u v : Fock.State} {A B : Fock.Kernel} {m : ℝ} {k p : Space3} {g h : Last.Proper} {L : Lorentz}
    {f : SpaceTest} {c : Label} {l r : Words Label}

open Reeh (response response_apply)
def frameOf (g : Last.Proper) : Frame := ⟨g,0⟩

def dual (g : Last.Proper) : H4 →L[ℝ] H4 :=
  TensorWightman.QFT.Last.dualAction g

lemma dual_mom (g : Last.Proper) (p : H4) : mom (dual g p) = linear g (mom p) :=
  TensorWightman.QFT.Last.dual_momentum g p

lemma dual_point (m : ℝ) (g : Last.Proper) (k : Space3) :
    dual g (point m k) = point m (rotate m g k) := by
  apply mom.injective
  rw [dual_mom,mom_point,mom_point,four_rotate]

lemma dual_pair (m : ℝ) (g : Last.Proper) (k p : Space3) :
    dual g (two m (k,p)) = two m (rotate m g k,rotate m g p) := by
  simp only [two,map_add,dual_point]

lemma dual_transfer (m : ℝ) (g : Last.Proper) (k p : Space3) :
    dual g (Fock.transfer m (k,p)) = Fock.transfer m (rotate m g k,rotate m g p) := by
  simp only [Fock.transfer,map_sub,dual_point]

lemma event_map (g : Last.Proper) : Measure.map g.val.val volume = volume := by
  have h : LinearMap.det g.val.val.toLinearMap ≠ 0 := g.property.1.trans_ne one_ne_zero
  change Measure.map g.val.val.toLinearMap volume = _
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume h,g.property.1]
  simp

lemma event_orthogonal (g : Last.Proper) (x p : H4) :
    wave (g.val.val x) (dual g p) = wave x p := by
  change wave (g.val.val x) (TensorWightman.QFT.Last.dualAction g p) = _
  rw [wave,wave,TensorWightman.QFT.Last.dual_inner]

theorem response_frame (g : Last.Proper) (p : H4) (f : SpaceTest) :
    response (dual g p) ((frameOf g).onTest f) = response p f := by
  have hc : Continuous (fun x => wave x (dual g p)) :=
    Continuous.cexp ((Complex.continuous_ofReal.comp
      (continuous_const.inner continuous_id)).mul continuous_const)
  have hi := (((frameOf g).onTest f).continuous.fun_mul hc).aestronglyMeasurable
    (μ := Measure.map g.val.val volume)
  have he := integral_map g.val.val.continuous.measurable.aemeasurable hi
  rw [event_map] at he
  rw [response_apply,response_apply,he]
  apply integral_congr_ae
  filter_upwards with x
  have ht : (frameOf g).onTest f (g.val.val x) = f x := by
    simpa only [frameOf,add_zero] using! (frameOf g).pull_forward f x
  rw [ht,event_orthogonal]

end SpinGap.Pilot.Covariance
