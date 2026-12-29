module

public import PilotJoint
public import PilotGlobal
public import TensorWightman.Tests

@[expose] public section

/-! Joint real analyticity on the configuration space of separated
Euclidean pairs, and the ordered case for arbitrary numbers of gaps. -/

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

export TensorWightman.QFT.Pair (ordered_analytic)

def singletonCLM : Four →L[ℝ] Points 1 :=
  LinearMap.toContinuousLinearMap {
    toFun := single
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

lemma ordered_single_analytic (W : Dist 1) (hp : 0 < q.1) :
    AnalyticAt ℝ (fun u => value W (single u)) q :=
  (ordered_analytic W (single q) (fun _ => hp)).comp (f := singletonCLM) (singletonCLM.analyticAt q)

lemma E_analytic_upper (W : Kernel ι) (R : Rep ι) (hq : 0 < q.1) (i j : ι) :
    AnalyticAt ℝ (fun u => E W R u i j) q := by
  apply (ordered_single_analytic (W i j) hq).congr
  filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hq)] with u hu
  exact (E_time W R hu i j).symm

theorem E_analytic (h : Data W R) (i j : ι) :
    AnalyticOnNhd ℝ (fun q => E W R q i j) {q : Four | q ≠ 0} := by
  intro q hq
  change q ≠ 0 at hq
  rcases lt_trichotomy 0 q.1 with hp|he|hn
  · exact E_analytic_upper W R hp i j
  · let d := radial q.2
    have hv : q.2 ≠ 0 := fun e => hq (Prod.ext he.symm e)
    have hd : 0 < longitudinal d q.2 := (radial_axis _).symm ▸ radius_pos hv
    let D := rotate d (π/2)
    let A := R d (-((π:ℂ)/2 * Complex.I))
    have ht : 0 < (D q).1 := by simpa [D,rotate_time] using! hd
    apply ((ordered_single_analytic (W (A i) (A j)) ht).comp (D.analyticAt q)).congr
    filter_upwards [((long_cont d).comp continuous_snd).continuousAt.eventually
      (lt_mem_nhds hd)] with u hu
    exact (E_space h hu i j).symm
  · have ht : 0 < (-q).1 := neg_pos.mpr hn
    apply ((E_analytic_upper W R ht j i).comp
      (show AnalyticAt ℝ (fun q : Four => -q) q from analyticAt_id.neg)).congr
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds
      (show q ∈ ({0} : Set Four)ᶜ from hq)] with u hu
    exact (E_swap h hu i j).symm

end SpinGap.Pilot.Pair

namespace SpinGap.Pilot.Fields
open Profile
variable {Tag : Type} {r : Tag → ℕ} {W : Pair.Kernel (Index r)}

theorem Inputs.joint (h : Inputs W) (i j : Args r) :
    AnalyticOnNhd ℝ (fun q => euclid W q i j) {q : Four | q ≠ 0} :=
  Pair.E_analytic h.data (wick i) (wick j)

theorem Inputs.interchange (h : Inputs W) {q : Four} (hq : q ≠ 0) (i j : Args r) :
    euclid W q i j = euclid W (-q) j i := Pair.E_swap h.data hq (wick i) (wick j)

end SpinGap.Pilot.Fields
