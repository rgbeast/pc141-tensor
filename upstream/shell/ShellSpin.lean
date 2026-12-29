module

public import ShellContinuum

@[expose] public section

/-! Continuum support directly for the distributional spin test, using
only covariance, reality and the two-point tensor kernel. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Shell
open Profile Last Last.Bochner
open Spectrum Pairing FreeScalar
open Flux (Ix)
open Polarization (mass2 mass2_eq)
variable {m b : ℝ}
open Reconstruction Wightman Wightman.FieldsOn
open Reeh Criterion Reconstruction.Functionals
open Corr (SpaceTest)
variable {L : Type} [AddCommGroup L] [Module ℂ L] {W : Functionals L}
    {R : Labels L} {T : Ix → Ix → L} {p : Words L} {J : Finset L}
    {Tag : Type} {rank : Tag → ℕ}
variable {B : L} {f g : SpaceTest} {i j : Ix}

lemma mass_two (m : ℝ) (x : Pair) : invariantMass (two m x) = restMass m x := by
  rw [invariantMass,square_two]
  rfl

namespace TensorForm
variable (t : TensorForm W m T) (h : W.Covariant R) (hr : ∀ i j, W.A (T i j) = T i j)
    (hm : 0 < m)
include t h hr

lemma zero_iff {S : Set H4} (hs : IsOpen S) :
    SpectralZero (probeCoefficient W.W shiftTest T) S ↔
    pairMeasure m (two m ⁻¹' S) = 0 := by
  let V := W.space.vectors
  have he := t.probe_law hr
  rw [as_pair V h hr] at he ⊢
  unfold Cluster.pair
  rw [law_zero (orbit_regular V h (probeVector V T)) (congrFun he.symm) hs,
    Measure.map_apply (two_cont m).measurable hs.measurableSet]

include hm

theorem continuum : probeSupport W.W shiftTest T = Ici (2*m) := by
  rw [← mass_continuum hm]
  ext q
  refine forall_congr' fun b => forall_congr' fun _ => not_congr ?_
  have hc : Continuous invariantMass := by
    rw [mass_original]
    exact KL.mass_continuous.comp mom.continuous
  rw [t.zero_iff h hr (isOpen_Ioo.preimage hc),
    Measure.map_apply (mass_cont m).measurable measurableSet_Ioo]
  have he : invariantMass ∘ two m = restMass m := funext (mass_two m)
  rw [← preimage_comp,he]

theorem threshold (hb : 0 < b) :
    ScalarThreshold W.W shiftTest T b ↔ b ≤ 2*m := by
  refine ⟨fun hz => ?_,fun hl => Limits.below hb hl ((t.pairs hr).threshold h hm hr)⟩
  by_contra! hl
  rw [ScalarThreshold,t.zero_iff h hr (spinWindow_open _)] at hz
  obtain ⟨x,hx,_,ha⟩ := active_at hm (show 2*m < (b+2*m)/2 from by linarith)
  apply weighted_open hm ((spinWindow_open b).preimage (two_cont m)) _ ha hz
  have he : Real.sqrt (Last.square (two m x)) = (b+2*m)/2 :=
    (mass_two m x).trans hx
  exact ⟨Real.sqrt_pos.mp (by rw [he]; positivity),
    (Real.sqrt_lt' hb).mp (by rw [he]; linarith)⟩

end TensorForm

end SpinGap.Pilot.Shell
