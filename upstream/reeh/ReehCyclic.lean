module

public import ReehRegion
public import TensorWightman.ReehSchlieder

@[expose] public section

/-! Local cyclicity in every nonempty open region. Positivity of
energy alone propagates the zero of each translated suffix. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Reeh

export TensorWightman.QFT.Reeh (total_of_inner)

open Profile Last Last.Bochner
open Reconstruction
open Corr (SpaceTest)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {W : Functionals L}
    {M : Motion E} {V : Cyclic W.kernel E}
open Cluster
variable {U : Set H4} {u : E} {l r : Words L} {G : Set L} {N : ℕ}
export TensorWightman.QFT.Reeh (Kills)

namespace Spectrum
variable (s : Spectrum M V) (hu : IsOpen U)
include s hu

variable (hne : U.Nonempty)
include hne

theorem unrestricted (h : Kills V u U l) (p : Words L) :
    ⟪u,V.ket (l ++ p)⟫_ℂ = 0 :=
  TensorWightman.QFT.Reeh.Spectrum.unrestricted s hu hne h p

theorem separates (h : ∀ p, Localized U p → ⟪u,V.ket p⟫_ℂ = 0) : u = 0 :=
  TensorWightman.QFT.Reeh.Spectrum.separates s hu hne h

end Spectrum

theorem Spectrum.reeh_schlieder (s : Spectrum M V) (hu : IsOpen U) (hne : U.Nonempty) :
    Total (fun p : {p : Words L // Localized U p} => V.ket p.1) :=
  TensorWightman.QFT.Reeh.Spectrum.reeh_schlieder s hu hne

end SpinGap.Pilot.Reeh
