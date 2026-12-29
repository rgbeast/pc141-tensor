module

public import MultiExamples
public import MultiSigned

@[expose] public section

open scoped ContDiff

/-! Independent signatures for the multipoint proof. These tests
expand the physical normalization in the external statement and
allow no separate supplied spatial or temporal representation. -/
set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Function
open scoped Real InnerProductSpace
open SpinGap SpinGap.Profile SpinGap.Tube SpinGap.Pilot
open SpinGap.Pilot.Wightman SpinGap.Pilot.Multi
open SpinGap.Pilot.Fields (Index Args)
open SpinGap.Pilot.Wightman.Multiplet (polarizations)

namespace MultipointContract

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {d : Last.Data E}
    {Tag : Type} {r : Tag → ℕ} {n : ℕ} {κ : ℂ} {D : ℝ} {H : E →ₗ.[ℂ] E}

section Reading
variable {W : Wightman.System d L} (M : Multiplet W r) (A : StressTensor W)
    (u : Fin n → Args r) (hw : W.Fixed) (φ : Smear n)

example : AnalyticOnNhd ℝ (M.schwinger u) {x | Injective x} :=
  M.schwinger_analytic hw u

example (x : Points n) (p : Equiv.Perm (Fin n)) :
    M.schwinger (u ∘ p) (x ∘ p) = M.schwinger u x :=
  M.schwinger_perm hw u p x

example (x : Points n) (hx : Injective x) (a : Axis) (θ : ℝ) :
    M.schwinger u (a.rotate x θ) = M.schwinger (Fields.turn a θ ∘ u) x :=
  M.schwinger_rotate hw a θ u hx

example (u : Fin 3 → Args r) :
    M.chart (Tilt.quarter alongX) u Examples.triangle =
      M.chart (Tilt.quarter Examples.lateral) (u ∘ Examples.cycle)
        (Examples.triangle ∘ Examples.cycle) :=
  Examples.cyclic_reading M hw u

example (F G : Config r) (h : Upper F) (k : Upper G) :
    ⟪M.os F,M.os G⟫_ℂ = M.evaluate (theta F + G) :=
  M.os_gram hw h k

example (F : Config r) (h : Upper F) (s : ℝ) (hs : 0 ≤ s) :
    M.os (Multi.translate (s,0) F) = Wightman.System.heatOp d s (M.os F) :=
  M.os_time A hw h hs

example (J : M.Contains A) (F : Config r) (h : Simple F) (q : Four) (hq : q ∈ Multi.Off F)
    (j : Flux.Ix) : (∑ i, Flux.dg i (J.component F j i) q) = 0 :=
  J.conserved hw h hq j

example (J : M.Contains A) :
    Nonempty (Operator.Spatial A.input.R (J.wordMiddle φ u)) ∧
    (∀ j, Vacuum.FourierData A.input.R d.o (J.wordMiddle φ u j)) :=
  ⟨⟨J.wordSpatial hw φ u⟩,J.temporal hw φ u⟩

example (s : ℝ) (hs : 2 ≤ s) :
    -deriv (M.correlation φ u) s = response d (W.average (M.label ∘ u) φ) s :=
  M.minus_derivative A φ u hw hs

example (J : M.Contains A) (s : ℝ) (hs : 0 ≤ s)
    (v w : Multiplet.Contains.WordCut φ u s) :
    J.wordFlux φ u κ s v = J.wordFlux φ u κ s w :=
  J.unique_flux φ u κ hw hs v w

example (J : M.Contains A) (φ : Smear 0) (u : Fin 0 → Args r) (s : ℝ) :
    J.equation φ u κ s := J.empty_equation κ hw φ u s

example (hs : Submodule.span ℂ (range M.C) = ⊤) (hk : κ ≠ 0) (hh : Generates d H)
    (hD : 0 < D) (hσ : A.spin.map KL.mass (Ioo 0 D) = 0)
    (h : ∀ {m : ℕ} (i : Fin (m+1) → Index r) (ψ : Smear (m+1)) (s : ℝ), 2 < s →
      ∀ w : Multiplet.Contains.WordCut ψ (polarizations i) s,
        -deriv ((M.adjoin A).correlation ψ (polarizations i)) s =
          κ * ∑ c, Flux.eval (w.grad c) ((M.contains A).stress (domainMeasure ψ)
            (gapWord ψ (polarizations i)) (density ψ) s 0 c)) :
    d.J.projection {p | p 3 ∈ Ioo 0 (D/2)} = 0 ∧
    (∀ z ∈ reducedSpectrum H d.o, z.im = 0 ∧ D/2 ≤ z.re) := by
  have hn : M.Ward A κ := h
  have gap := hn.mass_gap hs hk hh hD hσ
  exact ⟨gap.2.2.2.1,gap.2.2.2.2.1⟩

end Reading

section External

variable {F : FieldsOn d L} (C : F.Components r) (A : F.CompactStress)

example (l : List (L × Corr.SpaceTest)) :
    (word F.system.field F.system.Ω l : E) = (word F.field ⟨d.o.Ω,F.vacuum⟩ l : E) :=
  F.same_words l

example (I : Set ℝ) (hI : MeasurableSet I) :
    (d.J.diagonal A.probe).map (fun p => Real.sqrt (Last.square p)) I = 0 ↔
      A.tensor.spin.map KL.mass I = 0 := A.null_iff hI

example : A.massLaw (Iic 0) = 0 := A.no_zero

example (hD : 0 < D) : Exponential A.tensor.signal D ↔ A.massLaw (Ioo 0 D) = 0 :=
  A.signal hD

example (hk : κ ≠ 0) (h : C.family.Ward A.tensor κ) (hD : 0 < D)
    (hσ : d.J.projection {p | 0 < Last.square p ∧ Last.square p < D^2} A.probe = 0) :
    d.J.projection {p | 0 < p 3 ∧ p 3 < D/2} = 0 ∧
    ∃! H : E →ₗ.[ℂ] E, Generates d H ∧ IsSelfAdjoint H ∧
      (∀ z ∈ reducedSpectrum H d.o, z.im = 0 ∧ D/2 ≤ z.re) :=
  FieldsOn.projection_gap hk h hD hσ

example (hk : κ ≠ 0) (h : C.family.Ward A.tensor κ) (hD : 0 < D)
    (hσ : A.massLaw (Ioo 0 D) = 0) :
    d.J.projection {p | p ≠ 0 ∧ Last.square p < (D/2)^2} = 0 :=
  FieldsOn.joint_gap hk h hD hσ

example (hk : κ ≠ 0) (h : C.family.Ward A.tensor κ) (hh : Generates d H)
    (hD : 0 < D) (hσ : A.massLaw (Ioo 0 D) = 0) (z : ℂ) (hz : z.re < D/2) :
    ∃ R : Operator.Op E, ReducedInverse H d.o z R ∧ ‖R‖ ≤ (D/2-z.re)⁻¹ :=
  (FieldsOn.mass_gap hk h hh hD hσ).2.2.2.2.2.2 z hz

example (hk : κ ≠ 0) (h : C.family.Ward A.tensor κ) (hh : Generates d H)
    (v : E) (hv : ⟪d.o.Ω,v⟫_ℂ = 0) (hn : v ≠ 0) :
    ∃ m Δ : ℝ, IsLeast (Complex.re '' reducedSpectrum H d.o) m ∧
      reducedSpectrum H d.o = {z | z.im = 0 ∧ m ≤ z.re} ∧
      IsLeast (massSupport A.massLaw) Δ ∧ m ≤ Δ ∧ Δ ≤ 2*m ∧
      (0 < m ↔ 0 < Δ) ∧ A.probe ≠ 0 ∧
      Tendsto (fun r => -Real.log (A.tensor.signal r) / r) atTop (𝓝 Δ) :=
  FieldsOn.two_sided hk h hh hv hn

example (B : Multiplet.Tests r) (hk : κ ≠ 0)
    (h : C.family.SparseWard A.tensor κ B) (hh : Generates d H)
    (hD : 0 < D) (hσ : A.massLaw (Ioo 0 D) = 0) :
    ∀ z ∈ reducedSpectrum H d.o, z.im = 0 ∧ D/2 ≤ z.re :=
  (FieldsOn.sparse_gap hk h hh hD hσ).2


example (hk : κ ≠ 0) (hD : 0 < D)
    (hσ : A.tensor.spin.map KL.mass (Ioo 0 D) = 0)
    (h : ∀ {m : ℕ} (i : Fin (m+1) → Index r) (f : Points (m+1) → ℝ),
      ContDiff ℝ ∞ f → HasCompactSupport f →
      (∀ x ∈ tsupport f, (∀ j, 0 < (x j).1) ∧ StrictMono (fun j => (x j).1)) →
      ∀ s : ℝ, 2 < s → ∀ χ : Four → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      (∀ x ∈ tsupport f, ∀ j : Fin (m+1),
        (χ =ᶠ[𝓝 (x j + (s/2,0))] fun _ => 1) ∧
        (χ =ᶠ[𝓝 (Corr.rt (x j + (s/2,0)))] fun _ => 0)) →
      -deriv (fun t => (C.family.adjoin A.tensor).smearedAt (polarizations i) f t 0) s =
        κ * ∑ c : Flux.Ix, ∫ q : Four, (Flux.partialD c χ q : ℂ) *
          (C.family.adjoin A.tensor).smearedAt (polarizations i) f s
            (single (Multiplet.tensor r (stressArg 0 c)) q)) :
    d.J.projection {p | p ≠ 0 ∧ Last.square p < (D/2)^2} = 0 ∧
    d.J.projection {p | p 3 ∈ Ioo 0 (D/2)} = 0 ∧
    (∃! H : E →ₗ.[ℂ] E, Generates d H ∧ IsSelfAdjoint H ∧
      (∀ z ∈ reducedSpectrum H d.o, z.im = 0 ∧ D/2 ≤ z.re)) ∧
    (∀ u : E, ⟪d.o.Ω,u⟫_ℂ = 0 → ∀ t : ℝ, 0 ≤ t →
      ‖Wightman.System.heatOp d t u‖ ≤ Real.exp (-(D/2*t)) * ‖u‖) :=
  FieldsOn.theorem_one (C := C) (A := A) hk h hD hσ

example (hk : κ ≠ 0) (h : C.family.EquationOne A.tensor κ) (hh : Generates d H)
    (v : E) (hv : ⟪d.o.Ω,v⟫_ℂ = 0) (hn : v ≠ 0) :
    ∃ m Δ : ℝ, IsLeast (Complex.re '' reducedSpectrum H d.o) m ∧
      IsLeast (massSupport (A.tensor.spin.map KL.mass)) Δ ∧ m ≤ Δ ∧ Δ ≤ 2*m ∧
      (0 < m ↔ 0 < Δ) :=
  FieldsOn.inequality_two hk h hh hv hn

example : C.family.EquationOne A.tensor κ ↔ C.family.SingleCut A.tensor κ :=
  C.family.equation_one_iff _ _ (C.family.generators C.span).fixed

example (u : Fin n → Args (Multiplet.augmentedRank r)) (v : Multiplet.RealTest n) (s : ℝ) (hs : 2 < s)
    (χ : Four → ℝ) (hc : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ)
    (he : Multiplet.separates v.f s χ) (c : Flux.Ix) :
    Integrable (v.summand u (C.family.contains A.tensor) χ s c) :=
  v.integrable u (C.family.contains A.tensor) (C.family.generators C.span).fixed hs hc hk he c

end External

end MultipointContract

#print axioms SpinGap.Pilot.Wightman.FieldsOn.theorem_one
#print axioms SpinGap.Pilot.Wightman.FieldsOn.inequality_two
#print axioms SpinGap.Pilot.Wightman.Multiplet.panel_profile
#print axioms SpinGap.Pilot.Wightman.Multiplet.RealTest.derivative
#print axioms SpinGap.Pilot.Wightman.Multiplet.RealTest.integrable
#print axioms SpinGap.Pilot.Wightman.Multiplet.equation_one_iff

#print axioms SpinGap.Pilot.Wightman.Multiplet.charts_agree
#print axioms SpinGap.Pilot.Wightman.Multiplet.schwinger_analytic
#print axioms SpinGap.Pilot.Wightman.Multiplet.schwinger_rotate
#print axioms SpinGap.Pilot.Wightman.Multiplet.Contains.conserved
#print axioms SpinGap.Pilot.Wightman.Multiplet.Contains.temporal
#print axioms SpinGap.Pilot.Wightman.Multiplet.minus_derivative
#print axioms SpinGap.Pilot.Wightman.Multiplet.Ward.mass_gap
#print axioms SpinGap.Pilot.Wightman.Multiplet.Ward.two_sided
#print axioms SpinGap.Pilot.Wightman.Multiplet.SparseWard.mass_gap
#print axioms SpinGap.Pilot.Wightman.FieldsOn.strong
#print axioms SpinGap.Pilot.Wightman.FieldsOn.CompactStress.null_iff
#print axioms SpinGap.Pilot.Wightman.FieldsOn.mass_gap
#print axioms SpinGap.Pilot.Wightman.FieldsOn.projection_gap
#print axioms SpinGap.Pilot.Wightman.FieldsOn.joint_gap
#print axioms SpinGap.Pilot.Wightman.FieldsOn.two_sided
#print axioms SpinGap.Pilot.Wightman.FieldsOn.sparse_two_sided
