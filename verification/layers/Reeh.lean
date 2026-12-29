module

public import ReehMain

@[expose] public section

/-! Public signatures for both the scalar and Hilbert space statements. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
open SpinGap SpinGap.Profile SpinGap.Pilot SpinGap.Pilot.Wightman SpinGap.Pilot.Last
open SpinGap.Pilot.Last.Bochner SpinGap.Pilot.Reconstruction
open Wightman.FieldsOn Diagonal
open Corr (SpaceTest)
open SpinGap.Pilot.Cluster

variable {L : Type} [AddCommGroup L] [Module ℂ L]
    {W : Functionals L} {R : Labels L} {Tag : Type} {r : Tag → ℕ}
    {G : Set L} {D : ℝ}


variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {V : Cyclic W.kernel E} {x : ℕ → H4} {N : ℕ} {X : Set SpaceTest}

open SpinGap.Pilot.Reeh SpinGap.Pilot.ChargeBoundary Reconstruction.Functionals
variable {U : Set H4} {a : ℝ} {f g : SpaceTest} {J : Finset L} {q : Window}

example (s : Reeh.Spectrum M V) (u : E) (l r : Words L) {x : H4}
    (h : ∀ᶠ y in 𝓝 x, ⟪u,V.ket (l ++ shiftWord y r)⟫_ℂ = 0) (z : H4) :
    ⟪u,V.ket (l ++ shiftWord z r)⟫_ℂ = 0 := s.unique u l r h z

example (s : Reeh.Spectrum M V) (hu : IsOpen U) (hne : U.Nonempty) :
    Total (fun p : {p : Words L // Localized U p} => V.ket p.1) :=
  s.reeh_schlieder hu hne

example (hg : G.Countable) : (selected G U N).Countable := countable_selected hg U N

example (s : Reeh.Spectrum M V) (hu : IsOpen U) (hne : U.Nonempty)
    (hg : Submodule.span ℂ G = ⊤) :
    Total (fun p : selected G U N => V.ket p.1) := s.sampled_total hu hne hg N

example (s : Reeh.Spectrum M V) (hu : IsOpen U) (hne : U.Nonempty)
    (hg : Submodule.span ℂ G = ⊤) : W.Excited ↔
    ∃ p ∈ selected G U N, W.W (dagger W.A p ++ p) ≠ conj (W.W p) * W.W p :=
  s.excited hu hne hg N

example {I : Type} [Fintype I] {p : I → Words L} {c : I → ℂ}
    (h : W.Covariant R) (hl : W.Local)
    (hs : ∀ p, SpectralZero (W.coefficient p p) futureSetᶜ) (hp : ∀ i, Compact (p i)) :
    (∑ i, conj (c i) * matrix W p c (dagger W.A (p i)) []) = 0 ↔
    ∀ l r, matrix W p c l r = 0 := verification h hl hs hp

example (hu : U ∈ 𝓝 (0 : H4)) : ∃ f, WaveTest U f := wave_test hu

example (s : WordSystem M V) (hf : WaveTest U f) (A : SpaceTest →L[ℂ] E)
    (h : Slides M U A) (hz : A f = 0) (hg : Inside U g) : A g = 0 :=
  one_local s hf A h hz hg

example (ha : 0 < a) : ∃ q : Window, ∃ f : SpaceTest,
    Window.Fits a q ∧ WaveTest (NearZero a) f := test_pair ha

variable (h : Conditions W R) (ha : 0 < a) (hq : Window.Fits a q)
    (hf : WaveTest (NearZero a) f)

include h ha hq hf in
example (A : TensorData W R) (B : L) : ChargeCheck W (A.T 0 0) B q.test f ↔
    (W.space.vectors.stress h A).Commutator B := operator_charge_iff h A ha hq hf B

include h ha hq hf in
example (A : Current W R) :
    residual W A.T J q.test f = 0 ↔
    ∃ K : TensorData W R, K.T = A.T ∧ ∀ B ∈ J, ScalarCharge W.W (A.T 0 0) B :=
  A.exact_criterion h ha hq hf

example (A : Current W R) : 0 ≤ residual W A.T J q.test f :=
  residual_nonneg W _ _ _ _

example (hu : IsOpen U) (hne : U.Nonempty) (hg : Submodule.span ℂ G = ⊤) :
    Base W R G U N ↔ Conditions W R := base_iff hu hne hg N

variable (A : Current W R) (C : Reconstruction.Components W R r)
    (hg : Submodule.span ℂ (J : Set L) = ⊤) (hz : residual W A.T J q.test f = 0)

include h ha hq hf hg hz C in
example : (W.space.vectors.components h C).family.EquationOne
    (W.space.vectors.stress h (A.stress h hf hz)).tensor (-1) :=
  A.ward h ha hq hf hz C hg

include h ha hq hf hg hz C in
example (hd : 0 < D) (ht : ScalarThreshold W.W shiftTest A.T D) :
    (physical h).J.projection {p | p ≠ 0 ∧ Last.square p < (D/2)^2} = 0 ∧
    (physical h).J.projection {p | p 3 ∈ Ioo 0 (D/2)} = 0 ∧
    (∃! H : W.Hilbert →ₗ.[ℂ] W.Hilbert, Generates (physical h) H ∧ IsSelfAdjoint H ∧
      (∀ z ∈ reducedSpectrum H (physical h).o, z.im = 0 ∧ D/2 ≤ z.re)) ∧
    (∀ u : W.Hilbert, ⟪(physical h).o.Ω,u⟫_ℂ = 0 → ∀ t : ℝ, 0 ≤ t →
      ‖System.heatOp (physical h) t u‖ ≤ Real.exp (-(D/2*t)) * ‖u‖) :=
  A.operator_gap h C ha hq hf hg hz hd ht

variable (b : Base W R (J : Set L) U N) (hu : IsOpen U) (hne : U.Nonempty)

include b hu hne ha hq hf hg hz C in
example (hd : 0 < D) (ht : ScalarThreshold W.W shiftTest A.T D) (p t : Words L) :
    SpectralZero (W.coefficient p t) {p | p ≠ 0 ∧ Last.square p < (D/2)^2} ∧
    SpectralZero (W.coefficient p t) {p | p 3 ∈ Ioo 0 (D/2)} :=
  b.gap hu hne A C ha hq hf hg hz hd ht p t

include b hu hne ha hq hf hg hz C in
example (he : W.Excited) :
    ∃ m Δ : ℝ, sampledEnergy W (J : Set L) (smears U N) = Iic m ∧
      IsLeast (probeSupport W.W shiftTest A.T) Δ ∧
      (∀ b : ℝ, 0 < b → (ScalarThreshold W.W shiftTest A.T b ↔ b ≤ Δ)) ∧
      0 ≤ m ∧ m ≤ Δ ∧ Δ ≤ 2*m ∧ (0 < m ↔ 0 < Δ) :=
  b.edges hu hne A C ha hq hf hg hz he

variable {d : Last.Data E} {F : FieldsOn d L} (C' : F.Components r) (hc : Compatible F R)
open Original

include C' hu hne in
example : Total (fun p : {p : Words L // Localized U p} => (F.polynomial p.1 : E)) :=
  original_cyclic C' hu hne

include C' hc ha hq hf in
example (K : F.CompactStress) :
    residual (functionals C') K.T J q.test f = 0 ↔ ∀ B ∈ J, K.Commutator B :=
  original_residual C' hc K ha hq hf

#print axioms SpinGap.Pilot.Reeh.Hol.maximum
#print axioms SpinGap.Pilot.Reeh.peak_inside
#print axioms SpinGap.Pilot.Reeh.peak_outside
#print axioms SpinGap.Pilot.Reeh.Approximable.unique
#print axioms SpinGap.Pilot.Reeh.laplace_hol
#print axioms SpinGap.Pilot.Reeh.reduce_small
#print axioms SpinGap.Pilot.Reeh.line_unique
#print axioms SpinGap.Pilot.Reeh.Spectrum.analytic
#print axioms SpinGap.Pilot.Reeh.local_growth
#print axioms SpinGap.Pilot.Reeh.moving_test
#print axioms SpinGap.Pilot.Reeh.word_growth
#print axioms SpinGap.Pilot.Reeh.cones_span
#print axioms SpinGap.Pilot.Reeh.Spectrum.propagates
#print axioms SpinGap.Pilot.Reeh.Spectrum.unique
#print axioms SpinGap.Pilot.Reeh.Spectrum.unrestricted
#print axioms SpinGap.Pilot.Reeh.Spectrum.separates
#print axioms SpinGap.Pilot.Reeh.Spectrum.reeh_schlieder
#print axioms SpinGap.Pilot.Reeh.local_determine
#print axioms SpinGap.Pilot.Reeh.countable_selected
#print axioms SpinGap.Pilot.Reeh.Spectrum.sampled_total
#print axioms SpinGap.Pilot.Reeh.Spectrum.excited
#print axioms SpinGap.Pilot.Reeh.common_exterior
#print axioms SpinGap.Pilot.Reeh.square_iff
#print axioms SpinGap.Pilot.Reeh.Spectrum.separating
#print axioms SpinGap.Pilot.Reeh.Spectrum.square_test
#print axioms SpinGap.Pilot.Reeh.verification
#print axioms SpinGap.Pilot.Reeh.term_summable
#print axioms SpinGap.Pilot.Reeh.series_apply
#print axioms SpinGap.Pilot.Reeh.response_convolution
#print axioms SpinGap.Pilot.Reeh.response_center
#print axioms SpinGap.Pilot.Reeh.piece_wave
#print axioms SpinGap.Pilot.Reeh.combined_response
#print axioms SpinGap.Pilot.Reeh.wave_test
#print axioms SpinGap.Pilot.Reeh.integrate_response
#print axioms SpinGap.Pilot.Reeh.WaveTest.detect
#print axioms SpinGap.Pilot.Reeh.one_local
#print axioms SpinGap.Pilot.Reeh.one_global
#print axioms SpinGap.Pilot.Reeh.field_equation
#print axioms SpinGap.Pilot.Reeh.symmetry_iff
#print axioms SpinGap.Pilot.Reeh.divergence_iff
#print axioms SpinGap.Pilot.Reeh.charge_test
#print axioms SpinGap.Pilot.Reeh.Window.exists_window
#print axioms SpinGap.Pilot.Reeh.slides
#print axioms SpinGap.Pilot.Reeh.fixed_action
#print axioms SpinGap.Pilot.Reeh.charge_iff
#print axioms SpinGap.Pilot.Reeh.operator_charge_iff
#print axioms SpinGap.Pilot.Reeh.residual_nonneg
#print axioms SpinGap.Pilot.Reeh.residual_zero
#print axioms SpinGap.Pilot.Reeh.test_pair
#print axioms SpinGap.Pilot.Reeh.Current.charges
#print axioms SpinGap.Pilot.Reeh.Current.exact_criterion
#print axioms SpinGap.Pilot.Reeh.Current.independent
#print axioms SpinGap.Pilot.Reeh.Current.ward
#print axioms SpinGap.Pilot.Reeh.simple_iff
#print axioms SpinGap.Pilot.Reeh.patch_absent
#print axioms SpinGap.Pilot.Reeh.patch_energy
#print axioms SpinGap.Pilot.Reeh.base_iff
#print axioms SpinGap.Pilot.Reeh.Current.gap
#print axioms SpinGap.Pilot.Reeh.Current.operator_gap
#print axioms SpinGap.Pilot.Reeh.Current.edges
#print axioms SpinGap.Pilot.Reeh.original_cyclic
#print axioms SpinGap.Pilot.Reeh.original_total
#print axioms SpinGap.Pilot.Reeh.original_charge
#print axioms SpinGap.Pilot.Reeh.original_residual
#print axioms SpinGap.Pilot.Reeh.Base.gap
#print axioms SpinGap.Pilot.Reeh.Base.edges
