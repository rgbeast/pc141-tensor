module

public import ReehBaire
public import ReehSpectrum
public import TensorWightman.LocalSpectrum

@[expose] public section

/-! Continuation of a zero on an open set for one translated suffix.
A fixed word to its left need not act boundedly on the Hilbert space. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Reeh

namespace Growth
export TensorWightman.QFT.Reeh.Growth (line)
end Growth

export TensorWightman.QFT.Reeh (Propagates)

namespace Propagates
export TensorWightman.QFT.Reeh.Propagates (from_neighborhood)
end Propagates

open Profile Last Last.Bochner
open Reconstruction
open Corr (SpaceTest)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {W : Functionals L}
    {M : Motion E} {V : Cyclic W.kernel E}
open Cluster

omit [CompleteSpace E] in
lemma word_growth (V : Cyclic W.kernel E) (l r : Words L) :
    Growth (fun x => V.ket (l ++ shiftWord x r)) :=
  TensorWightman.QFT.Reeh.word_growth V l r

lemma cones_span (x : H4) : ∃ b ∈ futureSet, x+b ∈ futureSet :=
  TensorWightman.QFT.Reeh.cones_span x

namespace Propagates
export TensorWightman.QFT.Reeh.Propagates (everywhere)
end Propagates

theorem Spectrum.propagates (s : Spectrum M V) (u : E) (l r : Words L) :
    Propagates (fun x => ⟪u,V.ket (l ++ shiftWord x r)⟫_ℂ) :=
  TensorWightman.QFT.Reeh.Spectrum.propagates s u l r

theorem Spectrum.unique (s : Spectrum M V) (u : E) (l r : Words L)
    {x : H4} (h : ∀ᶠ y in 𝓝 x, ⟪u,V.ket (l ++ shiftWord y r)⟫_ℂ = 0) (z : H4) :
    ⟪u,V.ket (l ++ shiftWord z r)⟫_ℂ = 0 :=
  TensorWightman.QFT.Reeh.Spectrum.unique s u l r h z

end SpinGap.Pilot.Reeh
