module

public import ReehSeparate
public import ReehDetect
public import TensorWightman.ReehSchlieder

@[expose] public section

/-! One wave test suffices for an operator-valued distribution that
is covariant on a neighborhood. Only its action on the vacuum is needed. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Reeh

export TensorWightman.QFT.Reeh (compact_partial shift_partial shift_negative)

open Profile Last Last.Bochner
open Reconstruction
open Corr (SpaceTest)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {W : Functionals L}
    {M : Motion E} {V : Cyclic W.kernel E}
open Cluster
variable {U : Set H4} {u : E} {l r : Words L} {G : Set L} {N : ℕ}
open Wightman
variable {I : Type} [Fintype I] {p : I → Words L} {c : I → ℂ}
open Flux (Ix)
variable {R : Labels L} {f g : SpaceTest} {T : Ix → Ix → L} {B : L}
export TensorWightman.QFT.Reeh (Slides)

variable (s : WordSystem M V) (hf : WaveTest U f)
include s hf

theorem one_local (A : SpaceTest →L[ℂ] E) (h : Slides M U A)
    (hz : A f = 0) (hg : Inside U g) : A g = 0 :=
  TensorWightman.QFT.Reeh.one_local s hf A h hz hg

theorem one_global (A : SpaceTest →L[ℂ] E)
    (h : ∀ x g, A (shiftTest x g) = M.shift x (A g))
    (hz : A f = 0) (g : SpaceTest) : A g = 0 :=
  TensorWightman.QFT.Reeh.one_global s hf A h hz g

end SpinGap.Pilot.Reeh
