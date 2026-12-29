module

public import ReconStress
public import TensorWightman.Uniqueness

@[expose] public section

/-! Recover scalar functionals from common-domain fields. Positivity,
the scalar slot condition and the adjoint operation follow from
their Hilbert space interpretation. -/
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Reconstruction
open Profile Last Last.Bochner Wightman
open Corr (SpaceTest)
open Wightman.FieldsOn
variable {L E : Type} [AddCommGroup L] [Module ℂ L]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {d : Last.Data E} {Tag : Type} {r : Tag → ℕ}
    {F : FieldsOn d L} (C : F.Components r)

namespace Original

omit [CompleteSpace E] in
lemma positive {I : Type} (a : I → E) : KernelPositive (fun i j => ⟪a i,a j⟫_ℂ) :=
  TensorWightman.QFT.Reconstruction.Original.positive a

export TensorWightman.QFT.Reconstruction.Original
  (involution matrix polynomial_cons product product_apply scalar scalar_at evaluation slots)

abbrev functionals (C : F.Components r) : Functionals L :=
  TensorWightman.QFT.Reconstruction.Original.functionals C

abbrev realization (C : F.Components r) : Cyclic (functionals C).kernel E :=
  TensorWightman.QFT.Reconstruction.Original.realization C

export TensorWightman.QFT.Reconstruction.Original (local_test)
end Original

end SpinGap.Pilot.Reconstruction
