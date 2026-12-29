module

public import MultiProbe

@[expose] public section

/-! Entry points for Stage I on an arbitrary common invariant field domain. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Wightman.FieldsOn
open TensorWightman.QFT.Wightman.FieldsOn (null_projection)
open Profile
open Corr (SpaceTest)
open Flux (Ix)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {d : Last.Data E}
variable (F : FieldsOn d L)

variable {F} {Tag : Type} {r : Tag → ℕ}
    {A : F.CompactStress} {C : F.Components r} {κ : ℂ} {D : ℝ} {H : E →ₗ.[ℂ] E}

open Diagonal

lemma CompactStress.threshold (A : F.CompactStress) {I : Set ℝ} (hI : MeasurableSet I) :
    A.massLaw I = 0 ↔ A.tensor.input.R.σ₂ I = 0 := by
  rw [A.null_iff hI,Measure.map_apply KL.mass_continuous.measurable hI,A.tensor.law.mass_zero hI]

/-- Theorem 1 using scalar Wightman continuity and compact test identities.
The mass test is on an explicit finite measure of the original joint PVM. -/
theorem mass_gap (hk : κ ≠ 0) (h : C.family.Ward A.tensor κ)
    (hh : Generates d H) (hD : 0 < D) (hσ : A.massLaw (Ioo 0 D) = 0) :
    IsSelfAdjoint H ∧ H.IsClosed ∧ Dense (H.domain : Set E) ∧
    d.J.projection {p | p 3 ∈ Ioo 0 (D/2)} = 0 ∧
    (∀ z ∈ reducedSpectrum H d.o, z.im = 0 ∧ D/2 ≤ z.re) ∧
    (∀ u : E, ⟪d.o.Ω,u⟫_ℂ = 0 → ∀ t : ℝ, 0 ≤ t →
      ‖System.heatOp d t u‖ ≤ Real.exp (-(D/2*t)) * ‖u‖) ∧
    (∀ z : ℂ, z.re < D/2 → ∃ R : Operator.Op E,
      ReducedInverse H d.o z R ∧ ‖R‖ ≤ (D/2-z.re)⁻¹) :=
  h.mass_gap C.span hk hh hD ((A.null_iff measurableSet_Ioo).mp hσ)

/-- A formulation entirely in terms of the original spectral
projections and the two smeared stress components. -/
theorem projection_gap (hk : κ ≠ 0) (h : C.family.Ward A.tensor κ)
    (hD : 0 < D)
    (hσ : d.J.projection {p | 0 < Last.square p ∧ Last.square p < D^2} A.probe = 0) :
    d.J.projection {p | 0 < p 3 ∧ p 3 < D/2} = 0 ∧
    ∃! H : E →ₗ.[ℂ] E, Generates d H ∧ IsSelfAdjoint H ∧
      (∀ z ∈ reducedSpectrum H d.o, z.im = 0 ∧ D/2 ≤ z.re) := by
  obtain ⟨H,hh,_⟩ := A.tensor.generator
  have h₁ := (A.project hD).mpr hσ
  exact ⟨(mass_gap hk h hh hD h₁).2.2.2.1,
    h.hamiltonian C.span hk hD ((A.null_iff measurableSet_Ioo).mp h₁)⟩

theorem sparse_gap {B : Multiplet.Tests r} (hk : κ ≠ 0) (h : C.family.SparseWard A.tensor κ B)
    (hh : Generates d H) (hD : 0 < D) (hσ : A.massLaw (Ioo 0 D) = 0) :
    d.J.projection {p | 0 < p 3 ∧ p 3 < D/2} = 0 ∧
    (∀ z ∈ reducedSpectrum H d.o, z.im = 0 ∧ D/2 ≤ z.re) :=
  let g := h.mass_gap C.span hk hh hD ((A.null_iff measurableSet_Ioo).mp hσ)
  ⟨g.2.2.2.1,g.2.2.2.2.1⟩

theorem sparse_two_sided {B : Multiplet.Tests r} (hk : κ ≠ 0) (h : C.family.SparseWard A.tensor κ B)
    (hh : Generates d H) {u : E} (hu : ⟪d.o.Ω,u⟫_ℂ = 0) (hn : u ≠ 0) :
    ∃ m Δ : ℝ, IsLeast (Complex.re '' reducedSpectrum H d.o) m ∧
      reducedSpectrum H d.o = {z | z.im = 0 ∧ m ≤ z.re} ∧
      IsLeast (massSupport A.massLaw) Δ ∧ m ≤ Δ ∧ Δ ≤ 2*m ∧
      (0 < m ↔ 0 < Δ) ∧ A.probe ≠ 0 ∧
      Tendsto (fun r => -Real.log (A.tensor.signal r) / r) atTop (𝓝 Δ) := by
  rw [A.support,← A.same_probe]
  exact h.two_sided C.span hk hh hu hn

/-- The positive mass support can accumulate at zero. The two edges
are both attained as minima of the respective closed sets. -/
theorem two_sided (hk : κ ≠ 0) (h : C.family.Ward A.tensor κ)
    (hh : Generates d H) {u : E} (hu : ⟪d.o.Ω,u⟫_ℂ = 0) (hn : u ≠ 0) :
    ∃ m Δ : ℝ, IsLeast (Complex.re '' reducedSpectrum H d.o) m ∧
      reducedSpectrum H d.o = {z | z.im = 0 ∧ m ≤ z.re} ∧
      IsLeast (massSupport A.massLaw) Δ ∧ m ≤ Δ ∧ Δ ≤ 2*m ∧
      (0 < m ↔ 0 < Δ) ∧ A.probe ≠ 0 ∧
      Tendsto (fun r => -Real.log (A.tensor.signal r) / r) atTop (𝓝 Δ) :=
  sparse_two_sided hk (h.sparse (C.family.generators C.span).fixed) hh hu hn

theorem transfer_gap (hk : κ ≠ 0) (h : C.family.Ward A.tensor κ)
    (hD : 0 < D) (hσ : A.massLaw (Ioo 0 D) = 0) {t : ℝ} (ht : 0 < t) :
    ‖System.heatOp d t - d.o.P‖ ≤ Real.exp (-(D/2*t)) ∧
    (1 : ℂ) ∈ spectrum ℂ (System.heatOp d t) ∧
    (∀ z ∈ spectrum ℂ (System.heatOp d t), z = 1 ∨
      (z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ Real.exp (-(D/2*t)))) ∧
    ∀ z ∈ spectrum ℂ (System.heatOp d t - d.o.P),
      z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ Real.exp (-(D/2*t)) := by
  have : Nontrivial E := ⟨d.o.Ω,0,by
    intro hz
    have he := d.o.normalized
    simp [hz] at he⟩
  exact (h.theory C.span hk).transfer_gap hD ((A.threshold measurableSet_Ioo).mp hσ) ht

/-- Return a vanishing set of positive-energy states to the input
joint measure. The origin alone is deleted before taking the cut. -/
lemma original_cut (A : F.CompactStress) {V : Set Four} (hV : MeasurableSet V)
    (ha : A.tensor.input.R.Absent V) :
    d.J.projection (Last.mom ⁻¹' (V \ {0})) = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  have hm := hV.diff (measurableSet_singleton (0 : Four))
  have h := (A.tensor.input.R.absent_iff_law hV).mp ha u
  rw [joint_punctured _ _ hV,A.tensor.input.original] at h
  change (d.J.diagonal u).map Last.mom (V \ {0}) = 0 at h
  rw [Measure.map_apply Last.mom.continuous.measurable hm] at h
  exact (null_projection d (Last.mom.continuous.measurable hm) u).mp h

/-- The conclusion excludes every nonzero lightlike momentum and all
positive masses strictly below D/2, even at unbounded energy. -/
theorem sparse_joint_gap {B : Multiplet.Tests r} (hk : κ ≠ 0)
    (h : C.family.SparseWard A.tensor κ B)
    (hD : 0 < D) (hσ : A.massLaw (Ioo 0 D) = 0) :
    d.J.projection {p | p ≠ 0 ∧ Last.square p < (D/2)^2} = 0 := by
  have : Nontrivial E := ⟨d.o.Ω,0,by
    intro hz
    have he := d.o.normalized
    simp [hz] at he⟩
  let V := {p : Four | Polarization.mass2 (KL.lower p) < (D/2)^2}
  have hm : MeasurableSet V := (isOpen_lt KL.invariant_continuous continuous_const).measurableSet
  have he : {p | p ≠ 0 ∧ Last.square p < (D/2)^2} = Last.mom ⁻¹' (V \ {0}) := by
    ext p
    simp only [V,mem_ofPred_eq,mem_preimage,Set.mem_sdiff,mem_singleton_iff,
      Last.square_mom,Null.inv_eq,map_eq_zero_iff _ Last.mom.injective,and_comm,Ne]
  rw [he]
  apply original_cut A hm
  intro u
  filter_upwards [A.tensor.input.R.supported u] with x hx hp hv
  by_contra hn
  have ha := ((h.theory C.span hk).mass_gap hD
    ((A.threshold measurableSet_Ioo).mp hσ)).2.2.1 _ (hx hp hn)
  apply (not_lt.mpr (le_sub_iff_add_le.mpr ha))
  change Polarization.mass2 (KL.lower (A.tensor.input.R.momentum x)) < (D/2)^2 at hv
  rw [Null.inv_eq,mink,← pow_two] at hv
  exact hv

theorem joint_gap (hk : κ ≠ 0) (h : C.family.Ward A.tensor κ)
    (hD : 0 < D) (hσ : A.massLaw (Ioo 0 D) = 0) :
    d.J.projection {p | p ≠ 0 ∧ Last.square p < (D/2)^2} = 0 :=
  sparse_joint_gap hk (h.sparse (C.family.generators C.span).fixed) hD hσ

end SpinGap.Pilot.Wightman.FieldsOn
