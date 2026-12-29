module

public import MultiWord

@[expose] public section

/-! The Stage I criterion on the original Wightman generators, with two explicit conditions. -/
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

open Fields (Index basis)
open Diagonal
variable (A : StressTensor W) (κ : ℂ)

def polarizations (i : Fin n → Index r) := original ∘ basis ∘ i

/-- Positive smooth samples, arbitrarily fine on one open patch per
list. The tests have unit mass in the original ordered gap variables. -/
structure Tests (r : Tag → ℕ) where
  patch : ∀ {n}, (Fin n → Index r) → Patch n
  samples : ∀ {n} (i : Fin n → Index r), Samples (patch i)

def TimeLaw (B : Tests r) : Prop :=
  ∀ {n} (i : Fin n → Index r) (k : ℕ),
    (M.contains A).Temporal ((B.samples i).test k) (polarizations i)

def TranslationLaw (B : Tests r) : Prop :=
  ∀ {n} (i : Fin n → Index r) (k : ℕ),
    (M.contains A).Normalized ((B.samples i).test k) (polarizations i) κ

def SparseLaw (B : Tests r) : Prop :=
  ∀ {n} (i : Fin n → Index r) (k : ℕ),
    (M.contains A).Sparse ((B.samples i).test k) (polarizations i) κ

variable {M A κ} {B : Tests r}

lemma TranslationLaw.sparse (h : M.TranslationLaw A κ B) : M.SparseLaw A κ B :=
  fun i k => (h i k).sparse

def SparseLaw.theory (h : M.SparseLaw A κ B) (ht : M.TimeLaw A B)
    (hs : Submodule.span ℂ (range M.C) = ⊤) (hk : κ ≠ 0) : Theory A.input.R where
  vacuum := d.o
  unique := A.input.vacuum.unique
  boost := A.input.covariance.boosts
  κ := κ
  nonzero := hk
  ι := (TensorWightman.QFT.Wightman.System.Labels (Index r)) × ℕ
  F := fun p => W.average (M.label ∘ basis ∘ p.1.2) ((B.samples p.1.2).test p.2)
  total := (M.generators hs).patch_total (fun i => B.patch i.2) (fun i => B.samples i.2)
  words := fun p => ⟨(h p.1.2 p.2).word (M.generators hs).fixed (ht p.1.2 p.2)⟩

/-- The threshold of the physical spin measure controls the projection,
the self-adjoint generator, the heat norm and the reduced resolvent. -/
theorem SparseLaw.gap (h : M.SparseLaw A κ B) (ht : M.TimeLaw A B)
    (hs : Submodule.span ℂ (range M.C) = ⊤) (hk : κ ≠ 0)
    {H : E →ₗ.[ℂ] E} (hh : Generates d H) {D : ℝ} (hD : 0 < D)
    (hσ : A.spin (StressTensor.window D) = 0) :
    IsSelfAdjoint H ∧ H.IsClosed ∧ Dense (H.domain : Set E) ∧
    d.J.projection {p | p 3 ∈ Ioo 0 (D/2)} = 0 ∧
    (∀ z ∈ reducedSpectrum H d.o, z.im = 0 ∧ D/2 ≤ z.re) ∧
    (∀ u : E, ⟪d.o.Ω,u⟫_ℂ = 0 → ∀ t : ℝ, 0 ≤ t →
      ‖A.input.R.U 0 t u‖ ≤ Real.exp (-(D/2*t)) * ‖u‖) ∧
    (∀ z : ℂ, z.re < D/2 → ∃ R : Operator.Op E,
      ReducedInverse H d.o z R ∧ ‖R‖ ≤ (D/2-z.re)⁻¹) := by
  have : Nontrivial E := ⟨d.o.Ω,0,by
    intro hz
    have he := d.o.normalized
    simp [hz] at he⟩
  let T := h.theory ht hs hk
  have h₁ := (A.law.condition hD).mpr hσ
  obtain ⟨ha,hc,hd,_,_,hz,hr⟩ := T.operator_gap hD h₁
  obtain ⟨_,hp,_,he⟩ := T.mass_gap hD h₁
  rw [← Generator.identify A.input.diagonal hh]
  rw [A.input.projection] at hp
  exact ⟨ha,hc,hd,hp,hz,he,hr⟩

theorem TranslationLaw.gap (h : M.TranslationLaw A κ B) (ht : M.TimeLaw A B)
    (hs : Submodule.span ℂ (range M.C) = ⊤) (hk : κ ≠ 0)
    {H : E →ₗ.[ℂ] E} (hh : Generates d H) {D : ℝ} (hD : 0 < D)
    (hσ : A.spin (StressTensor.window D) = 0) :
    d.J.projection {p | p 3 ∈ Ioo 0 (D/2)} = 0 ∧
    (∀ z ∈ reducedSpectrum H d.o, z.im = 0 ∧ D/2 ≤ z.re) :=
  let g := SparseLaw.gap h.sparse ht hs hk hh hD hσ
  ⟨g.2.2.2.1,g.2.2.2.2.1⟩

theorem SparseLaw.from_signal (h : M.SparseLaw A κ B) (ht : M.TimeLaw A B)
    (hs : Submodule.span ℂ (range M.C) = ⊤) (hk : κ ≠ 0)
    {H : E →ₗ.[ℂ] E} (hh : Generates d H) {D : ℝ} (hD : 0 < D)
    (hσ : Exponential A.signal D) :
    ∀ z ∈ reducedSpectrum H d.o, z.im = 0 ∧ D/2 ≤ z.re :=
  (h.gap ht hs hk hh hD ((A.criterion hD).mp hσ)).2.2.2.2.1

theorem SparseLaw.two_sided (h : M.SparseLaw A κ B) (ht : M.TimeLaw A B)
    (hs : Submodule.span ℂ (range M.C) = ⊤) (hk : κ ≠ 0)
    {H : E →ₗ.[ℂ] E} (hh : Generates d H)
    {u : E} (hu : ⟪d.o.Ω,u⟫_ℂ = 0) (hn : u ≠ 0) :
    ∃ m Δ : ℝ, IsLeast (Complex.re '' reducedSpectrum H d.o) m ∧
      reducedSpectrum H d.o = {z | z.im = 0 ∧ m ≤ z.re} ∧
      IsLeast (massSupport (A.spin.map KL.mass)) Δ ∧ m ≤ Δ ∧ Δ ≤ 2*m ∧
      (0 < m ↔ 0 < Δ) ∧ A.shear ≠ 0 ∧
      Tendsto (fun r => -Real.log (A.signal r) / r) atTop (𝓝 Δ) := by
  have : Nontrivial E := ⟨u,0,hn⟩
  let T := h.theory ht hs hk
  have he : A.input.R.states.Nonempty := Resolution.excited A.input.vacuum.unique hu hn
  obtain ⟨hσ,hΔ,hlo,hhi,hiff⟩ := T.two_sided he
  have hv : A.shear ≠ 0 := by
    intro hzero
    have hz := (A.single (B := Set.univ) MeasurableSet.univ).mpr (by rw [hzero,map_zero])
    apply hσ
    apply Measure.measure_univ_eq_zero.mp
    rw [A.law.mass_zero MeasurableSet.univ,preimage_univ]
    exact hz
  rw [← Generator.identify A.input.diagonal hh,A.support]
  exact ⟨_,_,(T.hamiltonian_bottom he).2,(T.full_spectra he zero_lt_one).1,hΔ,
    hlo,hhi,hiff,hv,A.log_rate hv⟩

end SpinGap.Pilot.Wightman.Multiplet
