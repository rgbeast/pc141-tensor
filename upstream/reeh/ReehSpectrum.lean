module

public import ReehVector
public import ReehLaplace
public import TensorWightman.LocalSpectrum

@[expose] public section

/-! A translated suffix has a bounded holomorphic extension on every
future-directed line when the bra is a polynomial vector. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Reeh

export TensorWightman.QFT.Reeh (positive_inner)

open Profile Last Last.Bochner
open Reconstruction
open Corr (SpaceTest)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {W : Functionals L}
    {M : Motion E} {V : Cyclic W.kernel E}
variable {a : H4}

export TensorWightman.QFT.Reeh (coefficient)

abbrev Spectrum (M : Motion E) (V : Cyclic W.kernel E) : Prop :=
  TensorWightman.QFT.Reeh.Spectrum M V

namespace Spectrum
export TensorWightman.QFT.Reeh.Spectrum (mk)

variable (s : Spectrum M V)
include s

lemma analytic (p : Words L) (v : E) (ha : a ∈ futureSet) :
    Boundary (fun t : ℝ => ⟪V.ket p,M.shift (t • a) v⟫_ℂ) :=
  TensorWightman.QFT.Reeh.Spectrum.analytic s p v ha

end Spectrum

end SpinGap.Pilot.Reeh
