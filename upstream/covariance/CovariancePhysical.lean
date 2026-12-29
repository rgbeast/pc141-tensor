module

public import CovarianceWords

@[expose] public section

/-! Unconditional joint PVM, uniqueness of the fixed vector up to
scalars and local cyclicity of the explicit GNS realization. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Covariance
open Profile Last Last.Bochner
open Shell Fock Reconstruction
open Corr (SpaceTest)
open Flux (Ix)
variable {n : ℕ} {u v : Fock.State} {A B : Fock.Kernel} {m : ℝ} {k p : Space3} {g : Last.Proper} {L : Lorentz}
    {f : SpaceTest} {c : Label} {l r : Words Label}

open Dynamics (region Six)
variable {S : Set H4}

def system (hm : 0 < m) : Last.Data (Fock.data m).Hilbert :=
  (Dynamics.vacuum_tests hm (covariance hm)).data

theorem spectral (hm : 0 < m) (hs : IsOpen S) :
    (system hm).J.projection S = 0 ↔ Disjoint S (region m) :=
  Dynamics.projection hm (covariance hm) hs

theorem six (hm : 0 < m) (hs : IsOpen S) :
    (system hm).J.projection S = 0 ↔ Six m S :=
  Dynamics.six_projection hm (covariance hm) hs

theorem mixed (hm : 0 < m) (hs : IsOpen S) :
    (∀ u v : (Fock.data m).Hilbert,
      SpectralZero (fun x => ⟪u,(system hm).M.shift x v⟫_ℂ) S) ↔ Disjoint S (region m) :=
  ((Dynamics.vacuum_tests hm (covariance hm)).mixed hs).symm.trans (spectral hm hs)

theorem unique (hm : 0 < m) (u : (Fock.data m).Hilbert)
    (h : ∀ x, (system hm).M.shift x u = u) : ∃ c : ℂ, c • (system hm).o.Ω = u :=
  (system hm).uniqueVacuum u h

theorem spectrum (hm : 0 < m) : Reeh.Spectrum (system hm).M (Dynamics.V m) :=
  ⟨(Dynamics.V m).translate (covariance hm),Dynamics.forward hm⟩

theorem cyclic (hm : 0 < m) (hs : IsOpen S) (hne : S.Nonempty) :
    Last.Total (fun p : {p : Words Label // Reeh.Localized S p} => (Dynamics.V m).ket p.1) :=
  (spectrum hm).reeh_schlieder hs hne

theorem sampled (hm : 0 < m) (hs : IsOpen S) (hne : S.Nonempty) (N : ℕ) :
    Last.Total (fun p : Reeh.selected (range basis) S N => (Dynamics.V m).ket p.1) :=
  (spectrum hm).sampled_total hs hne basis_span N

end SpinGap.Pilot.Covariance
