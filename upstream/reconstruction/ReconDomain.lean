module

public import ReconHilbert
public import TensorWightman.Poincare

@[expose] public section

/-! Tools for defining operators by their polynomial matrix elements.
Only the finite span is used as a domain. -/
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Reconstruction
open Profile Last Last.Bochner

variable {I : Type} {K : I → I → ℂ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (V : Cyclic K E)
namespace Cyclic
open TensorWightman.QFT.Reconstruction.Cyclic (domain)

/-- A pair of adjoint prescriptions on the generating family determines
a linear map on its span, even if the family has relations. -/
lemma implement (a b : I → I) (h : ∀ i j, K i (a j) = K (b i) j) (u : V.domain) :
    ∃ v : V.domain, ∀ i, ⟪V.ket i,(v : E)⟫_ℂ = ⟪V.ket (b i),(u : E)⟫_ℂ :=
  TensorWightman.QFT.Reconstruction.Cyclic.implement V a b h u

lemma operator_read (a b : I → I) (h : ∀ i j, K i (a j) = K (b i) j) (u : V.domain) (i : I) :
    ⟪V.ket i,(V.operator a b h u : E)⟫_ℂ = ⟪V.ket (b i),(u : E)⟫_ℂ :=
  TensorWightman.QFT.Reconstruction.Cyclic.operator_read V a b h u i

end Cyclic

end SpinGap.Pilot.Reconstruction
