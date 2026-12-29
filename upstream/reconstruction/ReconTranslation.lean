module

public import ReconWords
public import LawTransform
public import PilotModulation
public import PilotProducts
public import TensorWightman.Poincare

@[expose] public section

/-! The usual translated Schwartz test, constructed by conjugating
a continuous modulation with Fourier transform. Local continuity
of translated words follows from separate continuity in each slot. -/
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Reconstruction
open Profile Last Last.Bochner Wightman
open Corr (SpaceTest)

variable {L : Type} [AddCommGroup L] [Module ℂ L]

export TensorWightman.QFT.Reconstruction (shiftTest shiftWord shift_cons)

-- Keep these interface names for the original reconstruction contracts.
lemma shift_value (a : H4) (f : SpaceTest) (x : H4) : shiftTest a f x = f (x-a) :=
  TensorWightman.QFT.Reconstruction.shift_value a f x

lemma shift_continuous (f : SpaceTest) : Continuous (fun a => shiftTest a f) :=
  TensorWightman.QFT.Reconstruction.shift_continuous f

namespace Functionals
variable (W : Functionals L)

/-- Translate one block with an arbitrary fixed left context. -/
lemma continuous_block (l r : Words L) : Continuous (fun x => W.W (l ++ shiftWord x r)) :=
  TensorWightman.QFT.Reconstruction.Functionals.continuous_block W l r

end Functionals

end SpinGap.Pilot.Reconstruction
