module

public import ReconHilbert
public import PilotWightman
public import TensorWightman.Fields

@[expose] public section

/-! The vacuum functional on simple words. The slot condition is
separate Schwartz continuity and complex multilinearity on field
labels and tests. The positivity test uses finite polynomials. -/
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Reconstruction
open Profile Last Last.Bochner Wightman
open Corr (SpaceTest)

variable {L : Type} [AddCommGroup L] [Module ℂ L]

export TensorWightman.QFT.Reconstruction (Words dagger)

/-- This abbreviation keeps the application methods on the same vacuum functional. -/
abbrev Functionals (L : Type) [AddCommGroup L] [Module ℂ L] :=
  TensorWightman.QFT.Reconstruction.Functionals L

namespace Functionals
export TensorWightman.QFT.Reconstruction.Functionals (mk)

variable (W : Functionals L)

lemma at_slot (l r : Words L) (i : L) (f : SpaceTest) :
    W.W (l ++ (i,f) :: r) = W.slot l r i f :=
  TensorWightman.QFT.Reconstruction.Functionals.at_slot W l r i f

abbrev space : Realization W.kernel :=
  TensorWightman.QFT.Reconstruction.Functionals.space W

lemma tempered (l r : Words L) (i : L) :
    Continuous (fun f => W.W (l ++ (i,f) :: r)) :=
  TensorWightman.QFT.Reconstruction.Functionals.tempered W l r i

lemma adjoint (l : Words L) : W.W (dagger W.A l) = conj (W.W l) :=
  TensorWightman.QFT.Reconstruction.Functionals.adjoint W l

/-- Preserve the locality predicate used in the original proof-dependency checks. -/
abbrev Local : Prop := TensorWightman.QFT.Reconstruction.Functionals.Local W

end Functionals

end SpinGap.Pilot.Reconstruction
