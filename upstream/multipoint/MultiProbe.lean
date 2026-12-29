module

public import MultiCompactStress
public import TensorWightman.Reconstruction

@[expose] public section

/-! The finite spectral law of a single explicit vector in the original representation. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Wightman.FieldsOn
open TensorWightman.QFT.Wightman.FieldsOn (null_projection)
open Profile
open Corr (SpaceTest)
open Flux (Ix)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {d : Last.Data E}
variable (F : FieldsOn d L)

/-- Mass in the original time-last coordinates. -/
def invariantMass (p : H4) := Real.sqrt (Last.square p)

lemma mass_original : invariantMass = KL.mass ∘ Last.mom := by
  funext p
  rw [invariantMass,comp_apply,KL.mass,Null.inv_eq,Last.square_mom]

lemma measurable_mass : Measurable invariantMass := by
  rw [mass_original]
  exact KL.mass_continuous.measurable.comp Last.mom.continuous.measurable

variable {F} (A : F.CompactStress)

def CompactStress.massLaw := (d.J.diagonal A.probe).map invariantMass

instance CompactStress.finiteLaw : IsFiniteMeasure A.massLaw := by
  unfold CompactStress.massLaw
  infer_instance

theorem CompactStress.null_iff {I : Set ℝ} (hI : MeasurableSet I) :
    A.massLaw I = 0 ↔ A.tensor.spin.map KL.mass I = 0 := by
  rw [massLaw,Measure.map_apply measurable_mass hI,
    Measure.map_apply KL.mass_continuous.measurable hI,
    null_projection d (measurable_mass hI),A.tensor.single (KL.mass_continuous.measurable hI),
    A.same_probe,mass_original]
  rfl

theorem CompactStress.support :
    massSupport A.massLaw = massSupport (A.tensor.spin.map KL.mass) := by
  ext x
  exact forall_congr' fun r => forall_congr' fun _ => not_congr (A.null_iff measurableSet_Ioo)

lemma CompactStress.project {D : ℝ} (hD : 0 < D) :
    A.massLaw (Ioo 0 D) = 0 ↔
      d.J.projection {p | 0 < Last.square p ∧ Last.square p < D^2} A.probe = 0 := by
  rw [massLaw,Measure.map_apply measurable_mass measurableSet_Ioo,
    null_projection d (measurable_mass measurableSet_Ioo)]
  have he : invariantMass ⁻¹' Ioo 0 D = {p | 0 < Last.square p ∧ Last.square p < D^2} := by
    ext p
    simp only [mem_preimage,mem_Ioo,invariantMass,Real.sqrt_pos,mem_ofPred_eq]
    exact and_congr_right fun hp => Real.sqrt_lt hp.le hD.le
  rw [he]

theorem CompactStress.no_zero : A.massLaw (Iic 0) = 0 := by
  rw [A.null_iff measurableSet_Iic,Measure.map_apply KL.mass_continuous.measurable
    measurableSet_Iic,← A.tensor.law.mass_zero measurableSet_Iic]
  exact A.tensor.input.R.spin_positive

theorem CompactStress.signal {D : ℝ} (hD : 0 < D) :
    Exponential A.tensor.signal D ↔ A.massLaw (Ioo 0 D) = 0 := by
  rw [A.tensor.criterion hD,A.null_iff measurableSet_Ioo,Multiplet.spin_window A.tensor hD]

end SpinGap.Pilot.Wightman.FieldsOn
