module

public import WardVacuum

@[expose] public section

open scoped ContDiff

/-! The gap and the exact comparison using a real-time normalization
on vacuum functions. A spanning set independent of the covariant
component family can be used. -/
open MeasureTheory Set Filter Topology Function
open scoped Real InnerProductSpace
noncomputable section
namespace SpinGap.Pilot.Wightman.FieldsOn
open Profile Tube ChargeBoundary Multi
open Fields (Args)
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {d : Last.Data E}
    {F : FieldsOn d L} {A : F.CompactStress} {Tag Other : Type} {r : Tag → ℕ} {rank : Other → ℕ}
    {M : Multiplet F.system rank} {i : Fin n} {u : Fin n → Args rank} {q : Points n}
    {a : Four} {b : Space3 → ℝ} {hb : ContDiff ℝ ∞ b} {hk : HasCompactSupport b} {R : ℝ}


open Diagonal
variable {C : F.Components r} {D : ℝ} {H : E →ₗ.[ℂ] E} {G : Set L}

theorem proposition_one_b_vacuum (C : F.Components r)
    (hg : Submodule.span ℂ G = ⊤)
    (h : ∀ B ∈ G, ScalarCharge F.vacuumWord (A.T 0 0) B) :
    C.family.EquationOne A.tensor (-1) :=
  proposition_one_b fun _ => scalar_generators hg h _

/-- An interval in the finite measure of the original two-term stress
probe gives a joint exclusion and a gap on the vacuum complement. -/
theorem theorem_one_vacuum (C : F.Components r)
    (hg : Submodule.span ℂ G = ⊤)
    (h : ∀ B ∈ G, ScalarCharge F.vacuumWord (A.T 0 0) B)
    (hD : 0 < D) (hσ : A.massLaw (Ioo 0 D) = 0) :
    d.J.projection {p | p ≠ 0 ∧ Last.square p < (D/2)^2} = 0 ∧
    d.J.projection {p | p 3 ∈ Ioo 0 (D/2)} = 0 ∧
    (∃! H : E →ₗ.[ℂ] E, Generates d H ∧ IsSelfAdjoint H ∧
      (∀ z ∈ reducedSpectrum H d.o, z.im = 0 ∧ D/2 ≤ z.re)) ∧
    (∀ u : E, ⟪d.o.Ω,u⟫_ℂ = 0 → ∀ t : ℝ, 0 ≤ t →
      ‖System.heatOp d t u‖ ≤ Real.exp (-(D/2*t)) * ‖u‖) :=
  theorem_one (neg_ne_zero.mpr one_ne_zero) (proposition_one_b_vacuum C hg h)
    hD ((A.null_iff measurableSet_Ioo).mp hσ)

theorem inequality_two_vacuum (C : F.Components r)
    (hg : Submodule.span ℂ G = ⊤)
    (h : ∀ B ∈ G, ScalarCharge F.vacuumWord (A.T 0 0) B)
    (hh : Generates d H) {u : E} (hu : ⟪d.o.Ω,u⟫_ℂ = 0) (hn : u ≠ 0) :
    ∃ m Δ : ℝ, IsLeast (Complex.re '' reducedSpectrum H d.o) m ∧
      IsLeast (massSupport A.massLaw) Δ ∧ m ≤ Δ ∧ Δ ≤ 2*m ∧ (0 < m ↔ 0 < Δ) := by
  rw [A.support]
  exact inequality_two (neg_ne_zero.mpr one_ne_zero)
    (proposition_one_b_vacuum C hg h) hh hu hn

end SpinGap.Pilot.Wightman.FieldsOn
