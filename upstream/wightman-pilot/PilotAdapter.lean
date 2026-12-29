module

public import PilotLast
public import TensorWightman.Translation

@[expose] public section

/-! An adapter for the state and spectrum part of the time-last Wightman
specification. The field and label actions are not used in this step.
Only the underlying equivalence of the coordinate homeomorphism is needed. -/

open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal
noncomputable section
namespace SpinGap.Pilot.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

abbrev Motion (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  TensorWightman.QFT.Last.Motion E

namespace Motion
export TensorWightman.QFT.Last.Motion (mk)
end Motion

abbrev Joint (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] :=
  TensorWightman.QFT.Last.Joint E

namespace Joint
export TensorWightman.QFT.Last.Joint (mk)
end Joint

export TensorWightman.QFT.Last (charFun fourier)

abbrev Data (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] :=
  TensorWightman.QFT.Last.Data E

namespace Data
export TensorWightman.QFT.Last.Data (mk)

variable (d : Data E)

def dualBoost (b : Space3) (p : H4) : H4 := mom.symm (boost b (mom p))

theorem original_covariance (b : Space3) {S : Set H4} (hS : MeasurableSet S) :
    d.J.projection (dualBoost b ⁻¹' S) =
    (Action.V d.M.action (-b)).comp ((d.J.projection S).comp (Action.V d.M.action b)) := by
  have h := PVM.covariance d.J.pvm (A := d.M.action) d.spectral.coefficients b
    (mom.symm.continuous.measurable hS)
  have h' : mom ⁻¹' (mom.symm ⁻¹' S) = S := by ext p; simp
  change d.J.projection (dualBoost b ⁻¹' S) =
    (Action.V d.M.action (-b)).comp ((d.J.projection (mom ⁻¹' (mom.symm ⁻¹' S))).comp
      (Action.V d.M.action b)) at h
  rwa [h'] at h

theorem gap (a : StressInput d.spectral) (w : a.Remaining) {H : E →ₗ.[ℂ] E}
    (hh : Generator.Generates d.M.action H) {D : ℝ} (hD : 0 < D)
    (ht : Source.Absent d.J.pvm a.D (Ioo 0 D)) :
    IsSelfAdjoint H ∧ H.IsClosed ∧ Dense (H.domain : Set E) ∧
    d.J.projection {p | p 3 ∈ Ioo 0 (D/2)} = 0 ∧
    (∀ z ∈ reducedSpectrum H d.o, z.im = 0 ∧ D/2 ≤ z.re) :=
  a.original_gap w hh hD ht

end Data
end SpinGap.Pilot.Last
