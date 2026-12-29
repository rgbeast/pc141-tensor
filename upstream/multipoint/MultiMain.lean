module

public import MultiHypotheses

@[expose] public section

/-! Stage I from the time-last operator axioms, conserved stress and the translation identity. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Wightman.Multiplet
open Profile Tube
open Multi
open Fields (Args turn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : Wightman.System d L} {n : ℕ}
    {Tag : Type} {r : Tag → ℕ} (M : Wightman.Multiplet W r)

open Diagonal
variable {M} {A : StressTensor W} {κ : ℂ} {B : Tests r}
    {H : E →ₗ.[ℂ] E} {D : ℝ}

lemma spin_window (A : StressTensor W) (hD : 0 < D) :
    A.spin.map KL.mass (Ioo 0 D) = 0 ↔ A.spin (StressTensor.window D) = 0 := by
  rw [Measure.map_apply KL.mass_continuous.measurable measurableSet_Ioo,
    ← A.law.mass_zero measurableSet_Ioo,A.law.condition hD]
  rfl

/-- The local version (1a). The spectrum here is the reduced
resolvent spectrum of the original real-time Hamiltonian. -/
theorem SparseWard.mass_gap (h : M.SparseWard A κ B)
    (hs : Submodule.span ℂ (range M.C) = ⊤) (hk : κ ≠ 0)
    (hh : Generates d H) (hD : 0 < D) (hσ : A.spin.map KL.mass (Ioo 0 D) = 0) :
    IsSelfAdjoint H ∧ H.IsClosed ∧ Dense (H.domain : Set E) ∧
    d.J.projection {p | p 3 ∈ Ioo 0 (D/2)} = 0 ∧
    (∀ z ∈ reducedSpectrum H d.o, z.im = 0 ∧ D/2 ≤ z.re) ∧
    (∀ u : E, ⟪d.o.Ω,u⟫_ℂ = 0 → ∀ t : ℝ, 0 ≤ t →
      ‖System.heatOp d t u‖ ≤ Real.exp (-(D/2*t)) * ‖u‖) ∧
    (∀ z : ℂ, z.re < D/2 → ∃ R : Operator.Op E,
      ReducedInverse H d.o z R ∧ ‖R‖ ≤ (D/2-z.re)⁻¹) :=
  SparseLaw.gap ((sparse_iff (M.generators hs).fixed).mp h)
    (M.timeLaw A hs B) hs hk hh hD ((spin_window A hD).mp hσ)

/-- Theorem 1 with the compact identity (1). No spectral readings or
continuation data are required of the user. -/
theorem Ward.mass_gap (h : M.Ward A κ)
    (hs : Submodule.span ℂ (range M.C) = ⊤) (hk : κ ≠ 0)
    (hh : Generates d H) (hD : 0 < D) (hσ : A.spin.map KL.mass (Ioo 0 D) = 0) :
    IsSelfAdjoint H ∧ H.IsClosed ∧ Dense (H.domain : Set E) ∧
    d.J.projection {p | p 3 ∈ Ioo 0 (D/2)} = 0 ∧
    (∀ z ∈ reducedSpectrum H d.o, z.im = 0 ∧ D/2 ≤ z.re) ∧
    (∀ u : E, ⟪d.o.Ω,u⟫_ℂ = 0 → ∀ t : ℝ, 0 ≤ t →
      ‖System.heatOp d t u‖ ≤ Real.exp (-(D/2*t)) * ‖u‖) ∧
    (∀ z : ℂ, z.re < D/2 → ∃ R : Operator.Op E,
      ReducedInverse H d.o z R ∧ ‖R‖ ≤ (D/2-z.re)⁻¹) :=
  SparseWard.mass_gap (h.sparse (M.generators hs).fixed) hs hk hh hD hσ

/-- A version that also produces the real-time generator. -/
theorem Ward.hamiltonian (h : M.Ward A κ)
    (hs : Submodule.span ℂ (range M.C) = ⊤) (hk : κ ≠ 0)
    (hD : 0 < D) (hσ : A.spin.map KL.mass (Ioo 0 D) = 0) :
    ∃! H : E →ₗ.[ℂ] E, Generates d H ∧ IsSelfAdjoint H ∧
      (∀ z ∈ reducedSpectrum H d.o, z.im = 0 ∧ D/2 ≤ z.re) := by
  obtain ⟨H,hh,hu⟩ := A.generator
  have g := h.mass_gap hs hk hh hD hσ
  exact ⟨H,⟨hh,g.1,g.2.2.2.2.1⟩,fun K hK => hu K hK.1⟩

/-- Theorem 1a, including the two-sided threshold even at zero. -/
theorem SparseWard.two_sided (h : M.SparseWard A κ B)
    (hs : Submodule.span ℂ (range M.C) = ⊤) (hk : κ ≠ 0) (hh : Generates d H)
    {u : E} (hu : ⟪d.o.Ω,u⟫_ℂ = 0) (hn : u ≠ 0) :
    ∃ m Δ : ℝ, IsLeast (Complex.re '' reducedSpectrum H d.o) m ∧
      reducedSpectrum H d.o = {z | z.im = 0 ∧ m ≤ z.re} ∧
      IsLeast (massSupport (A.spin.map KL.mass)) Δ ∧ m ≤ Δ ∧ Δ ≤ 2*m ∧
      (0 < m ↔ 0 < Δ) ∧ A.shear ≠ 0 ∧
      Tendsto (fun r => -Real.log (A.signal r) / r) atTop (𝓝 Δ) :=
  SparseLaw.two_sided ((sparse_iff (M.generators hs).fixed).mp h)
    (M.timeLaw A hs B) hs hk hh hu hn

/-- Equation (2). A single excitation suffices, even without an
assumed positive threshold or a nonvanishing stress probe. -/
theorem Ward.two_sided (h : M.Ward A κ)
    (hs : Submodule.span ℂ (range M.C) = ⊤) (hk : κ ≠ 0) (hh : Generates d H)
    {u : E} (hu : ⟪d.o.Ω,u⟫_ℂ = 0) (hn : u ≠ 0) :
    ∃ m Δ : ℝ, IsLeast (Complex.re '' reducedSpectrum H d.o) m ∧
      reducedSpectrum H d.o = {z | z.im = 0 ∧ m ≤ z.re} ∧
      IsLeast (massSupport (A.spin.map KL.mass)) Δ ∧ m ≤ Δ ∧ Δ ≤ 2*m ∧
      (0 < m ↔ 0 < Δ) ∧ A.shear ≠ 0 ∧
      Tendsto (fun r => -Real.log (A.signal r) / r) atTop (𝓝 Δ) :=
  SparseWard.two_sided (h.sparse (M.generators hs).fixed) hs hk hh hu hn

theorem Ward.from_signal (h : M.Ward A κ)
    (hs : Submodule.span ℂ (range M.C) = ⊤) (hk : κ ≠ 0)
    (hh : Generates d H) (hD : 0 < D) (hσ : Exponential A.signal D) :
    ∀ z ∈ reducedSpectrum H d.o, z.im = 0 ∧ D/2 ≤ z.re :=
  (h.mass_gap hs hk hh hD ((spin_window A hD).mpr ((A.criterion hD).mp hσ))).2.2.2.2.1

theorem Ward.from_projection (h : M.Ward A κ)
    (hs : Submodule.span ℂ (range M.C) = ⊤) (hk : κ ≠ 0)
    (hh : Generates d H) (hD : 0 < D)
    (hσ : d.J.projection (Last.mom ⁻¹' StressTensor.window D) A.shear = 0) :
    ∀ z ∈ reducedSpectrum H d.o, z.im = 0 ∧ D/2 ≤ z.re :=
  h.from_signal hs hk hh hD ((A.projection hD).mpr hσ)

end SpinGap.Pilot.Wightman.Multiplet
