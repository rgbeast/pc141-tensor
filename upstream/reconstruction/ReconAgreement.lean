module

public import ReconOriginal
public import ReconTransport
public import TensorWightman.Uniqueness

@[expose] public section

/-! Compatibility with a given operator representation. On the
polynomial core the fields agree exactly. For translations, the
joint resolution and generator need no additional compatibility
assumptions with the reconstructed operators. -/
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Reconstruction
open TensorWightman.QFT.Wightman.FieldsOn (null_projection)
open Profile Last Last.Bochner Wightman
open Corr (SpaceTest)
open Wightman.FieldsOn
variable {L E : Type} [AddCommGroup L] [Module ℂ L]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {d : Last.Data E} {Tag : Type} {r : Tag → ℕ}
    {F : FieldsOn d L} (C : F.Components r)

namespace Original

theorem fields_agree (i : L) (f : SpaceTest) :
    (realization C).field i f = F.restrictedAt i f :=
  TensorWightman.QFT.Reconstruction.Original.fields_agree C i f

export TensorWightman.QFT.Reconstruction.Original (translated_tests translation coefficient)

theorem forward (l : Words L) :
    SpectralZero ((functionals C).coefficient l l) Last.futureSetᶜ :=
  TensorWightman.QFT.Reconstruction.Original.forward C l

variable {R : Labels L} (h : Conditions (functionals C) R)

export TensorWightman.QFT.Reconstruction.Original (translations_agree)

theorem projections_agree {S : Set H4} (hs : MeasurableSet S) :
    ((realization C).data h).J.projection S = d.J.projection S :=
  TensorWightman.QFT.Reconstruction.Original.projections_agree C h hs

theorem generator_agrees (H : E →ₗ.[ℂ] E) :
    Generates ((realization C).data h) H ↔ Generates d H :=
  TensorWightman.QFT.Reconstruction.Original.generator_agrees C h H

end Original

end SpinGap.Pilot.Reconstruction
