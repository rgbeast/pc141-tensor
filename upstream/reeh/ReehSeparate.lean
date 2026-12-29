module

public import ReehExterior
public import TensorWightman.ReehSchlieder

@[expose] public section

/-! The vacuum is separating for compactly supported polynomial
identities. One squared norm computed entirely from vacuum values
determines every matrix element with arbitrary spectators. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Reeh

export TensorWightman.QFT.Reeh (matrix)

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
export TensorWightman.QFT.Reeh (squareTest vector bra)

variable (V)

export TensorWightman.QFT.Reeh (at_vacuum at_word)

omit [CompleteSpace E] in
theorem square_iff : squareTest W p c = 0 ↔ vector V p c = 0 :=
  TensorWightman.QFT.Reeh.square_iff V

variable {V}

theorem Spectrum.separating (s : Spectrum M V) (hl : W.Local) (hp : ∀ i, Compact (p i))
    (h : vector V p c = 0) (l r : Words L) : matrix W p c l r = 0 :=
  TensorWightman.QFT.Reeh.Spectrum.separating s hl hp h l r

theorem Spectrum.square_test (s : Spectrum M V) (hl : W.Local) (hp : ∀ i, Compact (p i)) :
    squareTest W p c = 0 ↔ ∀ l r, matrix W p c l r = 0 :=
  TensorWightman.QFT.Reeh.Spectrum.square_test s hl hp

export TensorWightman.QFT.Reeh (spec)

theorem verification {R : Labels L} (h : W.Covariant R) (hl : W.Local)
    (hs : ∀ p, SpectralZero (W.coefficient p p) futureSetᶜ) (hp : ∀ i, Compact (p i)) :
    squareTest W p c = 0 ↔ ∀ l r, matrix W p c l r = 0 :=
  TensorWightman.QFT.Reeh.verification h hl hs hp

end SpinGap.Pilot.Reeh
