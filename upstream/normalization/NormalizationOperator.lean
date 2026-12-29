module

public import NormalizationTable

@[expose] public section

/-! Sharpness as a statement about the self-adjoint Hamiltonian, stress
spectrum and heat signal, with only positive mass as input. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Normalization
open Profile Last Last.Bochner
open Shell Fock Reconstruction
open Corr (SpaceTest)
open Flux (Ix)
open Complex (I)
open Pairing (dot)
open FreeScalar (energy)
open FreeScalar (Pair)
variable {K : Pair → ℂ} {A : Fock.Kernel}
variable {m : ℝ} {i j : Ix} {k p : Space3} {x : H4} {n : ℕ}
open Wightman Causal Locality
open ChargeBoundary (Plateau NearZero)
open Reeh (Window response response_apply Inside)
open Dynamics (xyz)
variable {q : Window} {a : ℝ}
attribute [local instance] volumeSpace
variable {u v : Fock.State} {α β : Space3 → ℂ} {f g : SpaceTest} {l : Fock.Momenta}
open Wightman.FieldsOn
open Covariance (labels generators current multiplet)
open Diagonal
variable {D : ℝ} {B : Label} {J : Finset Label}

theorem saturation (hm : 0 < m) :
    ∃! H : (Fock.data m).Hilbert →ₗ.[ℂ] (Fock.data m).Hilbert,
      Generates (Covariance.system hm) H ∧ IsSelfAdjoint H ∧
      energyTests (fun l => (Fock.data m).coefficient l l) = Iic m ∧
      reducedSpectrum H (Covariance.system hm).o = {w | w.im = 0 ∧ m ≤ w.re} ∧
      IsLeast (probeSupport (Fock.data m).W shiftTest T) (2*m) ∧
      (∀ b : ℝ, 0 < b → (ScalarThreshold (Fock.data m).W shiftTest T b ↔ b ≤ 2*m)) ∧
      (Functionals.stress (Locality.conditions hm) (Locality.stress hm)).probe ≠ 0 ∧
      Tendsto (fun a => -Real.log ((Functionals.stress (Locality.conditions hm) (Locality.stress hm)).tensor.signal a) / a)
        atTop (𝓝 (2*m)) :=
  Covariance.saturation hm (Locality.locality hm) (Criterion.standard 1) (charges hm _)

end SpinGap.Pilot.Normalization
