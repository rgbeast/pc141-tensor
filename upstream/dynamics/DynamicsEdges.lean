module

public import DynamicsSector

@[expose] public section

/-! Exact spectral edges of the explicit word functional. No hypothesis
on charge commutators or space-time symmetries is used. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Dynamics
open Profile Last Last.Bochner
open Shell Fock Reconstruction
open Corr (SpaceTest)
open Flux (Ix)
variable {n : ℕ} {u v : Fock.State} {A B : Fock.Kernel} {m : ℝ}
    {f g : SpaceTest} {c : Label} {l r : Words Label}

open Wightman.FieldsOn
variable {b : ℝ} {S : Set H4}

theorem gap (hm : 0 < m) (l : Words Label) :
    SpectralZero ((Fock.data m).coefficient l l) (lowMass m) := by
  apply avoids
  intro n z h
  cases n with
  | zero => exact h.1 (total_nil m z)
  | succ n => exact not_lt.mpr (nonempty_floor hm z).2 h.2

theorem cutoff (hm : 0 < m) : Limits.cuts (Fock.data m) = Iic m := by
  ext b
  constructor
  · intro h
    obtain ⟨μ,hμ,hr,he⟩ := (scalar_form m).heat hm
    have hv := h [(φ,TensorWightman.QFT.Wightman.System.smear Pilot.heat)]
    dsimp only at hv
    rw [he,char_zero_iff (energyWindow_open b),energy_cut hm hr b] at hv
    exact hv
  · intro hb l
    apply avoids
    intro n z h
    cases n with
    | zero => exact (lt_irrefl (0:ℝ)) (by simpa only [total_nil,PiLp.zero_apply] using! h.1)
    | succ n => exact not_lt.mpr ((show b ≤ m from hb).trans (nonempty_floor hm z).1) h.2

lemma spin_zero (m : ℝ) (hs : IsOpen S) :
    SpectralZero (probeCoefficient (Fock.data m).W shiftTest T) S ↔
    pairMeasure m (two m ⁻¹' S) = 0 := by
  rw [spin_coefficient,char_zero_iff hs,
    Measure.map_apply (two_cont m).measurable hs.measurableSet]

theorem continuum (hm : 0 < m) :
    probeSupport (Fock.data m).W shiftTest T = Ici (2*m) := by
  rw [← mass_continuum hm]
  ext q
  refine forall_congr' fun b => forall_congr' fun _ => not_congr ?_
  have hc : Continuous invariantMass := by
    rw [mass_original]
    exact KL.mass_continuous.comp mom.continuous
  rw [spin_zero m (isOpen_Ioo.preimage hc),
    Measure.map_apply (FreeScalar.mass_cont m).measurable measurableSet_Ioo]
  have he : invariantMass ∘ two m = FreeScalar.restMass m := funext (mass_two m)
  rw [← preimage_comp,he]

theorem threshold (hm : 0 < m) (hb : 0 < b) :
    ScalarThreshold (Fock.data m).W shiftTest T b ↔ b ≤ 2*m := by
  have ht : ScalarThreshold (Fock.data m).W shiftTest T (2*m) := by
    rw [ScalarThreshold,spin_coefficient]
    exact char_zero (pair_cut hm _)
  refine ⟨fun hz => ?_,fun hl => Limits.below hb hl ht⟩
  by_contra! hl
  rw [ScalarThreshold,spin_zero m (spinWindow_open _)] at hz
  obtain ⟨x,hx,_,ha⟩ := active_at hm (show 2*m < (b+2*m)/2 from by linarith)
  apply weighted_open hm ((spinWindow_open b).preimage (two_cont m)) _ ha hz
  have he : Real.sqrt (Last.square (two m x)) = (b+2*m)/2 := (mass_two m x).trans hx
  exact ⟨Real.sqrt_pos.mp (by rw [he]; positivity),
    (Real.sqrt_lt' hb).mp (by rw [he]; linarith)⟩

theorem edges (hm : 0 < m) : Limits.Edges (Fock.data m) T m (2*m) :=
  ⟨cutoff hm,(continuum hm).symm ▸ isLeast_Ici,fun _ => threshold hm,hm.le,by linarith,le_rfl⟩

theorem optimal (hm : 0 < m) :
    IsGreatest {r : ℝ | ∀ b : ℝ, 0 < b → ScalarThreshold (Fock.data m).W shiftTest T b →
      r*b ∈ Limits.cuts (Fock.data m)} (1/2) := by
  constructor
  · intro b hb ht
    rw [cutoff hm,mem_Iic]
    linarith [(threshold hm hb).mp ht]
  · intro r h
    have he := h _ (mul_pos two_pos hm) ((threshold hm (mul_pos two_pos hm)).mpr le_rfl)
    rw [cutoff hm,mem_Iic] at he
    nlinarith

end SpinGap.Pilot.Dynamics
