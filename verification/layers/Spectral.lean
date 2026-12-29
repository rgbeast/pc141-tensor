module

public import LawEdges

@[expose] public section

/-! Public checks independent of the internal proof layout. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
open SpinGap SpinGap.Pilot SpinGap.Profile
open SpinGap.Pilot.Wightman SpinGap.Pilot.Last SpinGap.Pilot.Last.Bochner
open FieldsOn Diagonal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : Motion E} {μ : Measure H4} {u v : E} {S T : Set H4}

example (f g : SchwartzMap H4 ℂ) (hg : ∀ p, g p = conj (f p) * f p)
    (h : Continuous (fun x => U.shift x u)) :
    (∫ x, FourierTransform.fourierCLE ℂ (SchwartzMap _ ℂ) g x * ⟪u,U.shift ((2*Real.pi) • x) u⟫_ℂ)
      = ⟪vector U u f,vector U u f⟫_ℂ := Regular.square h f g hg

example (h : Continuous (fun x => U.shift x u)) :
    ∃ ν : Measure H4, IsFiniteMeasure ν ∧ (ν univ).toReal = ‖u‖^2 ∧
      ∀ x, (∫ p, Complex.exp (⟪p,x⟫_ℝ * Complex.I) ∂ν) = ⟪u,U.shift x u⟫_ℂ :=
  ⟨Regular.lawMeasure h,Regular.finite h,Regular.total h,Regular.bochner h⟩

example [IsFiniteMeasure μ] (h : Law U u μ) (hS : MeasurableSet S) :
    Law U (h.cut hS) (μ.restrict S) := h.restricted hS

example [IsFiniteMeasure μ] (h : Law U u μ) (R : ℕ → Set H4)
    (hr : ∀ i, MeasurableSet (R i)) (hd : Pairwise (fun i j => Disjoint (R i) (R j))) :
    HasSum (fun i => h.cut (hr i)) (h.cut (MeasurableSet.iUnion hr)) := h.cut_sum R hr hd

example (r : ScalarLaws U) (hS : MeasurableSet S) (hT : MeasurableSet T) :
    (r.joint.projection S).comp (r.joint.projection T) = r.joint.projection (S ∩ T) ∧
    ContinuousLinearMap.adjoint (r.joint.projection S) = r.joint.projection S :=
  ⟨r.joint.intersection S T hS hT,r.joint.selfAdjoint S hS⟩

variable {I : Type} {o : Vacuum.State E} {a : I → E} {t : VacuumTests U o a}

example (hd : Dense (Submodule.span ℂ (range a) : Set E))
    (hc : ∀ i, ContinuousAt (fun x => ⟪a i,U.shift x (a i)⟫_ℂ) 0) :
    ∀ w : E, Continuous (fun x => U.shift x w) := Total.regular hd hc

example (hd : Total a) (h : Clusters U o a) (hu : ∀ x, U.shift x u = u) :
    ∃ c : ℂ, c • o.Ω = u := h.unique hd u hu

example (t : VacuumTests U o a) : t.data.J.projection futureSetᶜ = 0 := t.data.positiveEnergy

example (t : VacuumTests U o a) (J : Joint E) (hJ : ∀ w, Law U w (J.diagonal w))
    (hS : MeasurableSet S) : J.projection S = t.data.J.projection S := t.unique_measure J hJ hS

example (t : VacuumTests U o a) (hs : IsOpen S) :
    t.data.J.projection S = 0 ↔ ∀ i, SpectralZero (fun x => ⟪a i,U.shift x (a i)⟫_ℂ) S :=
  t.excluded hs

example (t : VacuumTests U o a) (hs : IsOpen S) :
    t.data.J.projection S = 0 ↔ ∀ w z : E, ∀ f : SchwartzMap H4 ℂ, HasCompactSupport ⇑f →
      tsupport f ⊆ S →
      (∫ x, FourierTransform.fourierCLE ℂ (SchwartzMap _ ℂ) f x * ⟪w,U.shift ((2*Real.pi) • x) z⟫_ℂ) = 0 :=
  t.mixed hs

variable {L : Type} [AddCommGroup L] [Module ℂ L] {B : FieldsOn t.data L} {Z : B.CompactStress}
    {G : Set L} {Tag : Type} {r : Tag → ℕ} {D : ℝ} {H : E →ₗ.[ℂ] E}

example (Z : B.CompactStress) (hD : 0 < D) :
    ScalarThreshold B.vacuumWord B.translated Z.T D ↔ Z.tensor.spin.map KL.mass (Ioo 0 D) = 0 :=
  threshold_spin Z hD

example (Z : B.CompactStress) :
    probeSupport B.vacuumWord B.translated Z.T = massSupport Z.massLaw := probe_support Z

example (C : B.Components r) (hg : Submodule.span ℂ G = ⊤)
    (h : ∀ b ∈ G, ScalarCharge B.vacuumWord (Z.T 0 0) b)
    (hD : 0 < D) (hσ : ScalarThreshold B.vacuumWord B.translated Z.T D) :
    t.data.J.projection {p | p ≠ 0 ∧ Last.square p < (D/2)^2} = 0 ∧
    t.data.J.projection {p | p 3 ∈ Ioo 0 (D/2)} = 0 ∧
    (∃! H : E →ₗ.[ℂ] E, Generates t.data H ∧ IsSelfAdjoint H ∧
      (∀ z ∈ reducedSpectrum H o, z.im = 0 ∧ D/2 ≤ z.re)) ∧
    (∀ w : E, ⟪o.Ω,w⟫_ℂ = 0 → ∀ s : ℝ, 0 ≤ s →
      ‖System.heatOp t.data s w‖ ≤ Real.exp (-(D/2*s)) * ‖w‖) :=
  theorem_one_scalar C hg h hD hσ

example (C : B.Components r) (hg : Submodule.span ℂ G = ⊤)
    (h : ∀ b ∈ G, ScalarCharge B.vacuumWord (Z.T 0 0) b)
    (hD : 0 < D) (hσ : ScalarThreshold B.vacuumWord B.translated Z.T D) :
    SpectralZero (fun x => ⟪u,U.shift x v⟫_ℂ) {p | p ≠ 0 ∧ Last.square p < (D/2)^2} ∧
    SpectralZero (fun x => ⟪u,U.shift x v⟫_ℂ) {p | p 3 ∈ Ioo 0 (D/2)} :=
  scalar_mixed_exclusion C hg h hD hσ u v

example (C : B.Components r) (hg : Submodule.span ℂ G = ⊤)
    (h : ∀ b ∈ G, ScalarCharge B.vacuumWord (Z.T 0 0) b)
    (hh : Generates t.data H) (hu : ⟪o.Ω,u⟫_ℂ = 0) (hn : u ≠ 0) :
    ∃ m Δ : ℝ, energyTests (fun i x => ⟪a i,U.shift x (a i)⟫_ℂ) = Iic m ∧
      IsLeast (Complex.re '' reducedSpectrum H o) m ∧
      reducedSpectrum H o = {z | z.im = 0 ∧ m ≤ z.re} ∧
      IsLeast (probeSupport B.vacuumWord B.translated Z.T) Δ ∧
      (∀ b : ℝ, 0 < b → (ScalarThreshold B.vacuumWord B.translated Z.T b ↔ b ≤ Δ)) ∧
      0 ≤ m ∧ m ≤ Δ ∧ Δ ≤ 2*m ∧ (0 < m ↔ 0 < Δ) ∧ Z.probe ≠ 0 ∧
      Tendsto (fun s => -Real.log (Z.tensor.signal s) / s) atTop (𝓝 Δ) :=
  inequality_two_scalar C hg h hh hu hn

#print axioms SpinGap.Pilot.Last.Bochner.Regular.bochner
#print axioms SpinGap.Pilot.Last.Bochner.Regular.total
#print axioms SpinGap.Pilot.Last.Bochner.Regular.spectral_zero_iff
#print axioms SpinGap.Pilot.Last.Bochner.Regular.compact_eval
#print axioms SpinGap.Pilot.Last.Bochner.Regular.average_limit
#print axioms SpinGap.Pilot.Last.Bochner.Regular.square
#print axioms SpinGap.Pilot.Last.Bochner.Regular.positive
#print axioms SpinGap.Pilot.Last.Bochner.Positive.represents
#print axioms SpinGap.Pilot.Last.Bochner.Positive.add_disjoint
#print axioms SpinGap.Pilot.Last.Bochner.correlation
#print axioms SpinGap.Pilot.Last.weighted_inversion
#print axioms SpinGap.Pilot.Last.weighted_eq
#print axioms SpinGap.Pilot.Last.modes_total
#print axioms SpinGap.Pilot.Last.gram_embed
#print axioms SpinGap.Pilot.Last.Law.cross_wave
#print axioms SpinGap.Pilot.Last.Law.restricted
#print axioms SpinGap.Pilot.Last.Law.cut_inter
#print axioms SpinGap.Pilot.Last.Law.cut_sum
#print axioms SpinGap.Pilot.Last.ScalarLaws.multiply
#print axioms SpinGap.Pilot.Last.ScalarLaws.canonical
#print axioms SpinGap.Pilot.Last.Total.regular
#print axioms SpinGap.Pilot.Last.Clusters.unique
#print axioms SpinGap.Pilot.Last.VacuumTests.excluded
#print axioms SpinGap.Pilot.Last.VacuumTests.unique_measure
#print axioms SpinGap.Pilot.Wightman.FieldsOn.CompactStress.probe_coefficient
#print axioms SpinGap.Pilot.Wightman.FieldsOn.threshold_spin
#print axioms SpinGap.Pilot.Wightman.FieldsOn.theorem_one_scalar
#print axioms SpinGap.Pilot.Wightman.FieldsOn.scalar_exclusion
#print axioms SpinGap.Pilot.Last.Law.mixed_zero
#print axioms SpinGap.Pilot.Last.VacuumTests.mixed
#print axioms SpinGap.Pilot.Wightman.FieldsOn.scalar_mixed_exclusion
#print axioms SpinGap.Pilot.Wightman.FieldsOn.probe_support
#print axioms SpinGap.Pilot.Wightman.FieldsOn.energy_tests
#print axioms SpinGap.Pilot.Wightman.FieldsOn.inequality_two_scalar
