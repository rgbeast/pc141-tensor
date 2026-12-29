module

public import ReconStress
public import TensorWightman.Reconstruction

@[expose] public section

/-! A scalar nontriviality test. One nonzero connected variance is
equivalent to the presence of excitations in a cyclic realization. -/
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Reconstruction
open Profile Last Last.Bochner Wightman
open Corr (SpaceTest)

variable {L : Type} [AddCommGroup L] [Module ℂ L]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {W : Functionals L} (V : Cyclic W.kernel E)

namespace Cyclic
open TensorWightman.QFT.Reconstruction.Cyclic (test)

theorem excited : W.Excited ↔ ∃ u : E, ⟪V.vacuum.Ω,u⟫_ℂ = 0 ∧ u ≠ 0 :=
  TensorWightman.QFT.Reconstruction.Cyclic.excited V

end Cyclic

end SpinGap.Pilot.Reconstruction
