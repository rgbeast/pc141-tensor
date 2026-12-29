module

public import PC141Operators

/-!
# Reduced energy ray of any nontrivial positive covariant translation system

No field labels or stress tensor enter the statement.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
open TensorWightman TensorWightman.QFT

namespace PC141.Observations.Energy

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open SpinGap.Diagonal
open SpinGap.Pilot (StressInput)

/-- The older joint resolution interface packages a spectral resolution
together with an auxiliary tensor. Set all its entries to zero. No Ward,
threshold, or even stress-field assumption is needed for the energy ray. -/
def bare (D : Last.Data E) : StressInput D.spectral where
  D := fun _ _ => 0
  laws := {
    translates := by intro i j p f g h; simp
    symmetric := by intros; rfl
    conserved := by intros; simp }
  light := by intro i j; rfl

theorem physical_ray (D : Last.Data E)
    {u : E} (hu : ⟪D.o.Ω,u⟫_ℂ = 0) (hn : u ≠ 0) :
    ∃ b : ℝ, 0 ≤ b ∧ (∀ c, D.J.projection (Last.energyBand c) = 0 ↔ c ≤ b) ∧
      SpinGap.reducedSpectrum D.hamiltonian D.o = {z | z.im = 0 ∧ b ≤ z.re} := by
  let B := bare D
  have he : B.R.states.Nonempty := Resolution.excited B.vacuum.unique hu hn
  refine ⟨B.R.gap,B.R.gap_nonneg he,?_,?_⟩
  · intro c
    rw [← B.R.projections.empty he,B.projection]
    rfl
  · have hg : SpinGap.Pilot.Generator.Generates D.spectral.A D.hamiltonian :=
      D.generates
    rw [← SpinGap.Pilot.Generator.identify B.diagonal hg]
    exact Resolution.reduced_ray B.vacuum.unique B.covariance.boosts he

theorem least {s : Set ℂ} {b : ℝ} (he : s = {z | z.im = 0 ∧ b ≤ z.re}) :
    IsLeast (Complex.re '' s) b := by
  subst s
  exact ⟨⟨(b:ℂ),⟨rfl,le_rfl⟩,rfl⟩,by rintro _ ⟨z,hz,rfl⟩; exact hz.2⟩

end PC141.Observations.Energy
