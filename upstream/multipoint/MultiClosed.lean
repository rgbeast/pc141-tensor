module

public import MultiJet

@[expose] public section

/-! Stability of the curl sector under Bochner integration. The diagonal representatives are used only almost everywhere. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Multi
open Profile Tube

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {P : PVM E} (F : P.Family) (Z : Set F.X)

/-- Vanishing on a given set of multiplicity indices. -/
def vanish : Submodule ℂ E where
  carrier := {u | ∀ᵐ x ∂F.measure, x ∈ Z → F.ψ u x = 0}
  zero_mem' := F.psi_zero.mono (fun _ he _ => he)
  add_mem' := by
    intro u v hu hv
    filter_upwards [hu,hv,Source.psi_add F u v] with x h k l hx
    rw [l,h hx,k hx,zero_add]
  smul_mem' := by
    intro c u h
    filter_upwards [h,Source.psi_smul F c u] with x h k hx
    rw [k,h hx,mul_zero]

lemma restrict_vanish {u : E} :
    u ∈ vanish F Z ↔ ∀ᵐ x ∂F.measure.restrict Z, F.ψ u x = 0 :=
  (ae_restrict_iff ((F.measurable_ψ u) (measurableSet_singleton 0))).symm

lemma vanishing_limit (u : E) {v : E} (hv : v ∈ vanish F Z) :
    (∫ x in Z, ‖F.ψ u x‖ ^ 2 ∂F.measure) ≤ ‖u - v‖ ^ 2 := by
  have he : (fun x => ‖F.ψ u x‖^2) =ᵐ[F.measure.restrict Z] fun x => ‖F.ψ (u-v) x‖^2 := by
    filter_upwards [(restrict_vanish F Z).mp hv,ae_restrict_of_ae (F.sub u v)] with x hx hh
    rw [hh,hx,sub_zero]
  rw [integral_congr_ae he,← F.norm (u-v)]
  exact setIntegral_le_integral (F.square _) (ae_of_all _ (fun _ => sq_nonneg _))

lemma closed_vanish : IsClosed (vanish F Z : Set E) := by
  apply isClosed_of_closure_subset
  intro u hu
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp hu
  have ht' := ((tendsto_const_nhds (x := u)).sub ht).norm.pow 2
  rw [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] at ht'
  have he : (∫ x in Z, ‖F.ψ u x‖ ^ 2 ∂F.measure) = 0 :=
    le_antisymm (ge_of_tendsto' ht' (fun n => vanishing_limit F Z u (hv n)))
      (integral_nonneg (fun x => sq_nonneg _))
  apply (restrict_vanish F Z).mpr
  have hz := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (F.square u).integrableOn).mp he
  filter_upwards [hz] with x hx
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]

lemma integral_vanish {f : Y → E} (hc : Continuous f) (h : ∀ y, f y ∈ vanish F Z) :
    (∫ y, f y ∂μ) ∈ vanish F Z := by
  let S := vanish F Z
  let : CompleteSpace S := (closed_vanish F Z).completeSpace_coe
  let g (y : Y) : S := ⟨f y,h y⟩
  have hg : Continuous g := hc.subtype_mk _
  change (∫ y, S.subtypeL (g y) ∂μ) ∈ S
  rw [S.subtypeL.integral_comp_comm (compact_int μ hg)]
  exact Subtype.property _

end SpinGap.Pilot.Multi

namespace SpinGap.Pilot.Wightman.StressTensor
open Profile Tube
open Multi
open Fields (Args turn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : Wightman.System d L} {n : ℕ}
    (A : StressTensor W)

open Operator
open Flux (Ix)
open Null (U V entry)
open TensorWightman.QFT.Wightman.Multiplet (multiplier)

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]

def sector :=
  vanish (Null.F d.spectral) {x | A.input.R.Silent x}

theorem mem_sector {u : E} : u ∈ A.sector ↔ A.input.R.Created u :=
  (Diagonal.Resolution.created_iff (R := A.input.R) (u := u)).symm

theorem closed_sector : IsClosed (A.sector : Set E) := closed_vanish _ _

theorem integrate_created {f : Y → E} (hc : Continuous f)
    (h : ∀ y, A.input.R.Created (f y)) :
    A.input.R.Created (∫ y, f y ∂μ) := by
  rw [← A.mem_sector]
  exact integral_vanish _ _ μ hc (fun y => A.mem_sector.mpr (h y))

lemma created_smul {u : E} (h : A.input.R.Created u) (z : ℂ) :
    A.input.R.Created (z • u) :=
  A.mem_sector.mp (A.sector.smul_mem _ (A.mem_sector.mpr h))

end SpinGap.Pilot.Wightman.StressTensor
