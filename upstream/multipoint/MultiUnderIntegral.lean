module

public import MultiConservation
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-! Differentiation under a compact superposition, locally off all its events. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Multi
open Profile Tube

open Metric

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] {q : Four}

def Partial (f : Four → Y → ℂ) (x : Four) (y : Y) := fderiv ℝ (fun z => f z y) x

def Good (f : Four → Y → ℂ) (p : Four × Y) :=
  ContinuousAt (uncurry f) p ∧ ContinuousAt (uncurry (Partial f)) p ∧
    DifferentiableAt ℝ (fun z => f z p.2) p.1

lemma uniform_good {f : Four → Y → ℂ}
    (h : ∀ y : Y, ∀ᶠ p in 𝓝 (q,y), Good f p) :
    ∃ U : Set Four, IsOpen U ∧ q ∈ U ∧ ∃ C : ℝ,
      ∀ x ∈ U, ∀ y, Good f (x,y) ∧ ‖Partial f x y‖ ≤ C := by
  have hs : ({q} : Set Four) ×ˢ (univ : Set Y) ⊆ interior {p | Good f p} := by
    rintro ⟨x,y⟩ ⟨hx,_⟩
    obtain rfl : x = q := hx
    exact mem_interior_iff_mem_nhds.mpr (h y)
  obtain ⟨u,v,hu,_,hqu,hv,he⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    isOpen_interior hs
  obtain ⟨δ,hδ,hd⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hu.mem_nhds (hqu (mem_singleton q)))
  have ht : ∀ x ∈ closedBall q δ, ∀ y, Good f (x,y) :=
    fun x hx y => (he.trans interior_subset) (a := (x,y)) ⟨hd hx,hv (mem_univ y)⟩
  have hc : ContinuousOn (uncurry (Partial f)) (closedBall q δ ×ˢ (univ : Set Y)) :=
    fun p hp => (ht _ hp.1 _).2.1.continuousWithinAt
  obtain ⟨C,hC⟩ := ((isCompact_closedBall q δ).prod isCompact_univ).exists_bound_of_continuousOn hc
  exact ⟨ball q δ,isOpen_ball,mem_ball_self hδ,C,fun x hx y =>
    ⟨ht x (ball_subset_closedBall hx) y,hC (x,y) ⟨ball_subset_closedBall hx,mem_univ _⟩⟩⟩

omit [CompactSpace Y] in
lemma section_cont {B : Type} [TopologicalSpace B] {f : Four → Y → B}
    (h : ∀ y, ContinuousAt (uncurry f) (q,y)) : Continuous (f q) :=
  continuous_iff_continuousAt.mpr (fun y => (h y).comp (f := fun z => (q,z))
    (continuousAt_const.prodMk continuousAt_id))

variable [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]

theorem integrate_smoothly {f : Four → Y → ℂ}
    (h : ∀ y : Y, ∀ᶠ p in 𝓝 (q,y), Good f p) :
    ContDiffAt ℝ 1 (fun x => ∫ y, f x y ∂μ) q ∧
      fderiv ℝ (fun x => ∫ y, f x y ∂μ) q = ∫ y, Partial f q y ∂μ := by
  obtain ⟨U,hU,hq,C,hC⟩ := uniform_good h
  have hc (x : Four) (hx : x ∈ U) : Continuous (f x) :=
    section_cont (fun y => (hC x hx y).1.1)
  have hc' (x : Four) (hx : x ∈ U) : Continuous (Partial f x) :=
    section_cont (fun y => (hC x hx y).1.2.1)
  have hd (x : Four) (hx : x ∈ U) :
      HasFDerivAt (fun z => ∫ y, f z y ∂μ) (∫ y, Partial f x y ∂μ) x := by
    obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp hU x hx
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := Partial f)
      (bound := fun _ => C) (Metric.ball_mem_nhds x hε)
      ((hU.eventually_mem hx).mono fun z hz => (hc _ hz).aestronglyMeasurable)
      (compact_int μ (hc x hx)) (hc' x hx).aestronglyMeasurable
      (ae_of_all _ (fun y z hz => (hC z (he hz) y).2)) (integrable_const C)
      (ae_of_all _ (fun y z hz => (hC z (he hz) y).1.2.2.hasFDerivAt))
  refine ⟨contDiffAt_one_iff.mpr ⟨_,U,hU.mem_nhds hq,?_,hd⟩,(hd q hq).fderiv⟩
  intro x hx
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_of_dominated (bound := fun _ => C) (F := Partial f)
  · exact (hU.eventually_mem hx).mono fun z hz => (hc' _ hz).aestronglyMeasurable
  · exact (hU.eventually_mem hx).mono fun z hz => ae_of_all _ (fun y => (hC z hz y).2)
  · exact integrable_const C
  exact ae_of_all _ (fun y => (hC x hx y).1.2.1.comp
    (f := fun z => (z,y)) (continuousAt_id.prodMk continuousAt_const))

theorem integrate_dg {f : Four → Y → ℂ}
    (h : ∀ y : Y, ∀ᶠ p in 𝓝 (q,y), Good f p) (i : Flux.Ix) :
    Flux.dg i (fun x => ∫ y, f x y ∂μ) q = ∫ y, Flux.dg i (fun z => f z y) q ∂μ := by
  let L := ContinuousLinearMap.apply ℝ ℂ (Flux.axis i)
  rw [Flux.dg,(integrate_smoothly μ h).2]
  exact (L.integral_comp_comm (compact_int μ
    (section_cont (f := Partial f) (q := q) (fun y => (h y).self_of_nhds.2.1)))).symm

lemma integrable_dg {f : Four → Y → ℂ}
    (h : ∀ y : Y, ∀ᶠ p in 𝓝 (q,y), Good f p) (i : Flux.Ix) :
    Integrable (fun y => Flux.dg i (fun z => f z y) q) μ := by
  let L := ContinuousLinearMap.apply ℝ ℂ (Flux.axis i)
  exact compact_int μ (L.continuous.comp (section_cont (f := Partial f) (q := q)
    (fun y => (h y).self_of_nhds.2.1)))

end SpinGap.Pilot.Multi

namespace SpinGap.Pilot.Multi
open Profile Tube
variable {Y : Type} [TopologicalSpace Y] {q : Four} {y : Y} {n : ℕ}
    {g : Points n × Four → ℂ} {x : Y → Points n} {c : Y → ℂ} {f : Four → Y → ℂ}

omit [TopologicalSpace Y] in
lemma pack_partial (he : ∀ z, f z y = c y * g (x y,z))
    (hg : DifferentiableAt ℝ g (x y,q)) :
    Partial f q y = c y • (fderiv ℝ g (x y,q)).comp (ContinuousLinearMap.inr ℝ (Points n) Four) ∧
      DifferentiableAt ℝ (fun z => f z y) q := by
  have hv : HasFDerivAt (fun z : Four => (x y,z)) (ContinuousLinearMap.inr ℝ (Points n) Four) q :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have hh := (hg.hasFDerivAt.comp (f := fun z => (x y,z)) q hv).const_mul (c y)
  rw [Partial,funext he]
  exact ⟨hh.fderiv,hh.differentiableAt⟩

lemma good_packed (hc : Continuous c) (hx : ContinuousAt x y)
    (he : ∀ᶠ t in 𝓝 y, ∀ z, f z t = c t * g (x t,z)) (hg : AnalyticAt ℝ g (x y,q)) :
    Good f (q,y) := by
  let φ : Four × Y → Points n × Four := fun p => (x p.2,p.1)
  have hφ : ContinuousAt φ (q,y) := (hx.comp continuousAt_snd).prodMk continuousAt_fst
  have hw : ContinuousAt (fun p : Four × Y => c p.2) (q,y) :=
    hc.continuousAt.comp continuousAt_snd
  have hh : ∀ᶠ p in 𝓝 (q,y), ∀ z, f z p.2 = c p.2 * g (x p.2,z) :=
    (show Tendsto Prod.snd (𝓝 (q,y)) (𝓝 y) from continuousAt_snd).eventually he
  have ha : AnalyticOnNhd ℝ g {p | AnalyticAt ℝ g p} := fun _ h => h
  let L := (ContinuousLinearMap.compL ℝ Four (Points n × Four) ℂ).flip
    (ContinuousLinearMap.inr ℝ (Points n) Four)
  refine ⟨(hw.mul (hg.continuousAt.comp (f := φ) hφ)).congr ?_,?_,
    (pack_partial he.self_of_nhds hg.differentiableAt).2⟩
  · exact hh.mono (fun p hp => (hp p.1).symm)
  · have hd := L.continuous.continuousAt.comp ((ha.fderiv _ hg).continuousAt.comp (f := φ) hφ)
    apply (hw.smul hd).congr
    filter_upwards [hh,hφ.eventually hg.eventually_analyticAt] with p hp h'
    exact (pack_partial hp h'.differentiableAt).1.symm

end SpinGap.Pilot.Multi
