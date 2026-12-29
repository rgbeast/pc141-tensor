module

public import ClustOriginal
public import TensorWightman.ClusterTests

@[expose] public section

/-! A conventional tensor representation induces a scalar Wightman
functional with the same action and the same compact stress tests.
No separate cluster or vacuum multiplicity test is needed. -/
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

abbrev Compatible (F : FieldsOn d L) (R : Labels L) : Prop :=
  TensorWightman.QFT.Cluster.Compatible F R

namespace Compatible
export TensorWightman.QFT.Cluster.Compatible (mk image tests)

variable (h : Compatible F R)

include h in
theorem invariant (a : Frame) (p : Words L) : F.vacuumWord (R.act a p) = F.vacuumWord p :=
  TensorWightman.QFT.Cluster.Compatible.invariant h a p

include h in
def stress (A : F.CompactStress) : TensorData (functionals C) R where
  T := A.T
  real := A.real
  boostLaw b i j := by rw [h.boost_labels]; exact A.boostLaw b i j
  symmetry i j f hf p q := by
    change F.vacuumWord _ = F.vacuumWord _
    rw [scalar_at,scalar_at,A.symmetry i j f hf]
  divergence j f hf p q := by
    have hx := congrArg (scalar F p) (A.divergence j f hf (F.polynomial q))
    simp only [map_sum,_root_.map_smul,map_zero,smul_eq_mul] at hx
    change (∑ i, (Polarization.sign i : ℂ) * F.vacuumWord (p ++ (A.T i j,partialLast i f)::q)) = 0
    simp_rw [scalar_at]
    exact hx

end Compatible

end SpinGap.Pilot.Cluster
