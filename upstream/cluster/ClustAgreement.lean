module

public import ClustCompatible
public import ClustInput
public import TensorWightman.ClusterTests

@[expose] public section

/-! Round trip from an operator theory to its vacuum functions and
back to the canonical completion. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Cluster
open Profile Last Last.Bochner
open Wightman Reconstruction
open Corr (SpaceTest)
variable {L E : Type} [AddCommGroup L] [Module ℂ L]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {d : Last.Data E} {Tag : Type} {r : Tag → ℕ}
    {F : FieldsOn d L} (C : F.Components r)
    {R : Labels L}
open Original

open Reconstruction.Functionals
namespace Compatible

variable (h : Compatible F R)

export TensorWightman.QFT.Cluster.Compatible (identify)

theorem identify_word (p : Words L) :
    identify C ((functionals C).space.vectors.ket p) = F.polynomial p :=
  TensorWightman.QFT.Cluster.Compatible.identify_word C p

theorem only_map (A : (functionals C).Hilbert ≃ₗᵢ[ℂ] E)
    (ha : ∀ p, A ((functionals C).space.vectors.ket p) = F.polynomial p) :
    A = identify C :=
  TensorWightman.QFT.Cluster.Compatible.only_map C A ha

theorem original_field (i : L) (f : SpaceTest) (u : (functionals C).space.vectors.domain) :
    let V := (functionals C).space.vectors
    V.transport (realization C) (V.field i f u) = F.restrictedAt i f (V.transport (realization C) u) :=
  TensorWightman.QFT.Cluster.Compatible.original_field C i f u

theorem original_group (g : d.M.G) (u : (functionals C).Hilbert) :
    identify C ((physical (h.conditions C)).M.onStates (show (physical (h.conditions C)).M.G
      from image d g) u) = d.M.onStates g (identify C u) :=
  TensorWightman.QFT.Cluster.Compatible.original_group C h g u

theorem original_projection {S : Set H4} (hs : MeasurableSet S)
    (u : (functionals C).Hilbert) :
    identify C ((physical (h.conditions C)).J.projection S u) =
      d.J.projection S (identify C u) :=
  TensorWightman.QFT.Cluster.Compatible.original_projection C h hs u

theorem original_generator {H : (functionals C).Hilbert →ₗ.[ℂ] (functionals C).Hilbert}
    {K : E →ₗ.[ℂ] E} (hh : Generates (physical (h.conditions C)) H) (hk : Generates d K)
    (u v : (functionals C).Hilbert) :
    (u,v) ∈ H.graph ↔ (identify C u,identify C v) ∈ K.graph :=
  TensorWightman.QFT.Cluster.Compatible.original_generator C h hh hk u v

theorem original_spin (A : F.CompactStress) {D : ℝ} (hd : 0 < D) :
    (Functionals.stress (h.conditions C) (h.stress C A)).tensor.spin.map KL.mass (Ioo 0 D) = 0 ↔
      A.tensor.spin.map KL.mass (Ioo 0 D) = 0 := by
  rw [← spin_test _ _ hd]
  have hc : FieldsOn.ScalarThreshold F.vacuumWord F.translated A.T D ↔
      A.tensor.spin.map KL.mass (Ioo 0 D) = 0 := by
    rw [FieldsOn.ScalarThreshold,A.probe_coefficient,← A.null_iff measurableSet_Ioo,A.project hd]
    let V := realization C
    have hm := (V.tests (h.conditions C)).absent (FieldsOn.spinWindow_open D) A.probe
    change SpectralZero (fun x => ⟪A.probe,((realization C).data
      (h.conditions C)).M.shift x A.probe⟫_ℂ) (FieldsOn.spinWindow D) ↔
      ((realization C).data (h.conditions C)).J.projection (FieldsOn.spinWindow D) A.probe = 0 at hm
    simp_rw [translations_agree C (h.conditions C),projections_agree C (h.conditions C)
      (FieldsOn.spinWindow_open D).measurableSet] at hm
    exact hm
  have hg : F.translated = shiftTest := funext (fun x => funext (translated_tests F x))
  rw [hg] at hc
  exact hc

end Compatible

end SpinGap.Pilot.Cluster
