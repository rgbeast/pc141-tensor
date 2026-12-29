module

public import ReconEdges
public import ReconAgreement
public import TensorWightman.Uniqueness

@[expose] public section

/-! Canonical endpoints. With no Hilbert space as input the operator
claims refer to the completion constructed from the vacuum values.
The scalar claims in ReconEdges do not mention this completion. -/
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Reconstruction
open Profile Last Last.Bochner Wightman
open Corr (SpaceTest)

variable {L : Type} [AddCommGroup L] [Module ℂ L]
    {W : Functionals L}
    {R : Labels L} {Tag : Type} {r : Tag → ℕ}
open Flux (Ix)
open Null (U entry)
open Fields (Index basis realBoost)

open Wightman.FieldsOn Diagonal

namespace Functionals
variable {G : Set L} {D : ℝ} (h : Conditions W R) (C : Components W R r) (A : TensorData W R)

abbrev physical (h : Conditions W R) : Last.Data W.Hilbert :=
  TensorWightman.QFT.Reconstruction.Functionals.physical h

abbrev observables (h : Conditions W R) : FieldsOn (physical h) L :=
  TensorWightman.QFT.Reconstruction.Functionals.observables h

abbrev components (h : Conditions W R) (C : Components W R r) : (observables h).Components r :=
  TensorWightman.QFT.Reconstruction.Functionals.components h C

def stress (h : Conditions W R) (A : TensorData W R) : (observables h).CompactStress :=
  W.space.vectors.stress h A

theorem recovers : (observables h).vacuumWord = W.W :=
  TensorWightman.QFT.Reconstruction.Functionals.recovers h

theorem ward (hg : Submodule.span ℂ G = ⊤)
    (hq : ∀ i ∈ G, ScalarCharge W.W (A.T 0 0) i) :
    (components h C).family.EquationOne (stress h A).tensor (-1) :=
  W.space.vectors.proposition_one_b h C A hg hq

theorem spin_test (hD : 0 < D) :
    ScalarThreshold W.W shiftTest A.T D ↔ (stress h A).tensor.spin.map KL.mass (Ioo 0 D) = 0 :=
  W.space.vectors.threshold_spin_iff h A hD

include C in
theorem operator_gap (hg : Submodule.span ℂ G = ⊤)
    (hq : ∀ i ∈ G, ScalarCharge W.W (A.T 0 0) i)
    (hD : 0 < D) (ht : ScalarThreshold W.W shiftTest A.T D) :
    (physical h).J.projection {p | p ≠ 0 ∧ Last.square p < (D/2)^2} = 0 ∧
    (physical h).J.projection {p | p 3 ∈ Ioo 0 (D/2)} = 0 ∧
    (∃! H : W.Hilbert →ₗ.[ℂ] W.Hilbert, Generates (physical h) H ∧ IsSelfAdjoint H ∧
      (∀ z ∈ reducedSpectrum H (physical h).o, z.im = 0 ∧ D/2 ≤ z.re)) ∧
    (∀ u : W.Hilbert, ⟪(physical h).o.Ω,u⟫_ℂ = 0 → ∀ s : ℝ, 0 ≤ s →
      ‖System.heatOp (physical h) s u‖ ≤ Real.exp (-(D/2*s)) * ‖u‖) :=
  W.space.vectors.theorem_one h C A hg hq hD ht

include C in
theorem operator_edges (hg : Submodule.span ℂ G = ⊤)
    (hq : ∀ i ∈ G, ScalarCharge W.W (A.T 0 0) i) (he : W.Excited) :
    ∃! H : W.Hilbert →ₗ.[ℂ] W.Hilbert, Generates (physical h) H ∧
      ∃ m Δ : ℝ, energyTests (fun l => W.coefficient l l) = Iic m ∧
        IsLeast (Complex.re '' reducedSpectrum H (physical h).o) m ∧
        reducedSpectrum H (physical h).o = {z | z.im = 0 ∧ m ≤ z.re} ∧
        IsLeast (probeSupport W.W shiftTest A.T) Δ ∧
        (∀ b : ℝ, 0 < b → (ScalarThreshold W.W shiftTest A.T b ↔ b ≤ Δ)) ∧
        0 ≤ m ∧ m ≤ Δ ∧ Δ ≤ 2*m ∧ (0 < m ↔ 0 < Δ) ∧ (stress h A).probe ≠ 0 ∧
        Tendsto (fun s => -Real.log ((stress h A).tensor.signal s) / s) atTop (𝓝 Δ) := by
  obtain ⟨H,hh,hu⟩ := W.space.vectors.generator h A
  exact ⟨H,⟨hh,W.space.vectors.inequality_two h C A hg hq he hh⟩,fun K hK => hu K hK.1⟩

end Functionals

end SpinGap.Pilot.Reconstruction
