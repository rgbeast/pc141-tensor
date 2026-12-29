module

public import CriterionMain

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

open SpinGap.Pilot.Criterion
open Flux (Ix)
variable {S : Set H4} {P : Probes D}

example (hs : IsOpen S) : ∃ g : SpaceTest, Mask S g := exists_mask hs

example (hg : Mask S g) {v : E} (hv : Regular M v) :
    (∫ x, g x * ⟪v,M.shift x v⟫_ℂ).re = 0 ↔ SpectralZero (pair M v v) S :=
  hg.detects hv

example (h : W.Covariant R) (hg : Mask S g) (p : Words L) :
    reading g (W.coefficient p p) = 0 ↔ SpectralZero (W.coefficient p p) S :=
  word_zero h hg p

example (h : W.Covariant R) (T : Ix → Ix → L) (ht : ∀ i j, W.A (T i j) = T i j)
    (hg : Mask (spinWindow D) g) : spinValue W T g = 0 ↔
    SpectralZero (probeCoefficient W.W shiftTest T) (spinWindow D) :=
  threshold_complex h ht hg

example (ha : 0 < a) : ∃ P : Probes D, P.a = a := probes_at ha D

example : Fintype.card (Criterion.Index J) = 132 + 9 * J.card := Criterion.count J

example (T : Ix → Ix → L) (z : Criterion.Index J) :
    (questions P W.A T J z).length ∈ Icc 2 4 := Criterion.size P _ T J z

example (T : Ix → Ix → L) :
    evaluate (W.W ∘ questions P W.A T J) =
      Reeh.residual W T J P.q.test P.f + (spinValue W T P.g).re := evaluate_eq P W T J

example {δ : ℝ} {x y : Criterion.Index J → ℂ} (h : ∀ i, ‖x i - y i‖ ≤ δ) :
    ‖evaluate x - evaluate y‖ ≤ (132 + 9 * (J.card : ℝ)) * δ := error_bound h

example (h : Conditions W R) (A : Current W R) :
    evaluate (W.W ∘ questions P W.A A.T J) = 0 ↔
      Normalized W R A.T J ∧ ScalarThreshold W.W shiftTest A.T D :=
  finite_criterion P h A

example (h : Conditions W R) (A : Current W R) (hD : 0 < D) :
    evaluate (W.W ∘ questions P W.A A.T J) = 0 ↔
      ∃ K : TensorData W R, K.T = A.T ∧
        (∀ B ∈ J, (Functionals.stress h K).Commutator B) ∧
        (Functionals.stress h K).tensor.spin.map KL.mass (Ioo 0 D) = 0 :=
  current_iff P h A hD

open Original
example {d : Last.Data E} {F : FieldsOn d L} (C : F.Components r)
    (h : Compatible F R) (A : F.CompactStress) (hD : 0 < D) :
    evaluate ((functionals C).W ∘ questions P (functionals C).A A.T J) = 0 ↔
      (∀ B ∈ J, A.Commutator B) ∧ A.tensor.spin.map KL.mass (Ioo 0 D) = 0 :=
  original_iff P C h A hD

example (hu : IsOpen U) (hne : U.Nonempty) (hg : Submodule.span ℂ G = ⊤) :
    Inputs W R G U N ↔ Conditions W R := inputs_iff hu hne hg N

variable (h : Conditions W R) (A : Current W R) (C : Reconstruction.Components W R r)
    (hg : Submodule.span ℂ (J : Set L) = ⊤)
    (hz : evaluate (W.W ∘ questions P W.A A.T J) = 0)

include h C hg hz in
example : ∃ K : TensorData W R, K.T = A.T ∧
    (Functionals.components h C).family.EquationOne (Functionals.stress h K).tensor (-1) :=
  Criterion.ward h A C hg hz

include h C hg hz in
example (hD : 0 < D) (p q : Words L) :
    SpectralZero (W.coefficient p q) {p | p ≠ 0 ∧ Last.square p < (D/2)^2} ∧
    SpectralZero (W.coefficient p q) {p | p 3 ∈ Ioo 0 (D/2)} :=
  Criterion.theorem_one h A C hg hz hD p q

include h C hg hz in
example (hD : 0 < D) :
    (physical h).J.projection {p | p ≠ 0 ∧ Last.square p < (D/2)^2} = 0 ∧
    (physical h).J.projection {p | p 3 ∈ Ioo 0 (D/2)} = 0 ∧
    (∃! H : W.Hilbert →ₗ.[ℂ] W.Hilbert, Generates (physical h) H ∧ IsSelfAdjoint H ∧
      (∀ z ∈ reducedSpectrum H (physical h).o, z.im = 0 ∧ D/2 ≤ z.re)) ∧
    (∀ u : W.Hilbert, ⟪(physical h).o.Ω,u⟫_ℂ = 0 → ∀ t : ℝ, 0 ≤ t →
      ‖System.heatOp (physical h) t u‖ ≤ Real.exp (-(D/2*t)) * ‖u‖) :=
  Criterion.operator_gap h A C hg hz hD

include h C hg in
example {ι : Type} {l : Filter ι} [l.NeBot] {x : ι → Criterion.Index J → ℂ}
    (hx : ∀ i, Tendsto (fun n => x n i) l (𝓝 (W.W (questions P W.A A.T J i))))
    (he : Tendsto (fun n => evaluate (x n)) l (𝓝 0)) (hD : 0 < D) (p q : Words L) :
    SpectralZero (W.coefficient p q) {p | p ≠ 0 ∧ Last.square p < (D/2)^2} ∧
    SpectralZero (W.coefficient p q) {p | p 3 ∈ Ioo 0 (D/2)} :=
  limit_gap h A hx he C hg hD p q

variable (b : Inputs W R (J : Set L) U N) (hu : IsOpen U) (hne : U.Nonempty)

include b hu hne C hg hz in
example (hD : 0 < D) (p q : Words L) :
    SpectralZero (W.coefficient p q) {p | p ≠ 0 ∧ Last.square p < (D/2)^2} ∧
    SpectralZero (W.coefficient p q) {p | p 3 ∈ Ioo 0 (D/2)} :=
  b.gap hu hne A C hg hz hD p q

include b hu hne C hg hz in
example (he : ∃ p ∈ selected (J : Set L) U N, W.W (dagger W.A p ++ p) ≠ conj (W.W p) * W.W p) :
    ∃ m Δ : ℝ, energyCuts W (J : Set L) U N = Iic m ∧
      spinCuts W W.A A.T J = Iic Δ ∧ IsLeast (probeSupport W.W shiftTest A.T) Δ ∧
      0 ≤ m ∧ m ≤ Δ ∧ Δ ≤ 2*m ∧ (0 < m ↔ 0 < Δ) :=
  b.edges hu hne A C hg hz he

#print axioms SpinGap.Pilot.Criterion.smooth_window
#print axioms SpinGap.Pilot.Criterion.exists_mask
#print axioms SpinGap.Pilot.Criterion.Mask.open_set
#print axioms SpinGap.Pilot.Criterion.Mask.measure_zero
#print axioms SpinGap.Pilot.Criterion.Mask.detects
#print axioms SpinGap.Pilot.Criterion.Mask.independent
#print axioms SpinGap.Pilot.Criterion.word_zero
#print axioms SpinGap.Pilot.Criterion.entry_eq
#print axioms SpinGap.Pilot.Criterion.as_pair
#print axioms SpinGap.Pilot.Criterion.spin_integral
#print axioms SpinGap.Pilot.Criterion.spin_real
#print axioms SpinGap.Pilot.Criterion.spin_nonneg
#print axioms SpinGap.Pilot.Criterion.spin_zero
#print axioms SpinGap.Pilot.Criterion.spin_positive
#print axioms SpinGap.Pilot.Criterion.threshold
#print axioms SpinGap.Pilot.Criterion.threshold_complex
#print axioms SpinGap.Pilot.Criterion.probes_at
#print axioms SpinGap.Pilot.Criterion.Probes.nonnegative
#print axioms SpinGap.Pilot.Criterion.Probes.criterion
#print axioms SpinGap.Pilot.Criterion.Probes.independent
#print axioms SpinGap.Pilot.Criterion.count
#print axioms SpinGap.Pilot.Criterion.size
#print axioms SpinGap.Pilot.Criterion.evaluate_eq
#print axioms SpinGap.Pilot.Criterion.finite_criterion
#print axioms SpinGap.Pilot.Criterion.same_value
#print axioms SpinGap.Pilot.Criterion.current_iff
#print axioms SpinGap.Pilot.Criterion.original_iff
#print axioms SpinGap.Pilot.Criterion.theorem_one
#print axioms SpinGap.Pilot.Criterion.operator_gap
#print axioms SpinGap.Pilot.Criterion.ward
#print axioms SpinGap.Pilot.Criterion.inputs_iff
#print axioms SpinGap.Pilot.Criterion.local_zero
#print axioms SpinGap.Pilot.Criterion.energy_eq
#print axioms SpinGap.Pilot.Criterion.inequality_two
#print axioms SpinGap.Pilot.Criterion.edge_sets
#print axioms SpinGap.Pilot.Criterion.error_bound
#print axioms SpinGap.Pilot.Criterion.continuous_evaluate
#print axioms SpinGap.Pilot.Criterion.rejects
#print axioms SpinGap.Pilot.Criterion.limit_eq
#print axioms SpinGap.Pilot.Criterion.limit_criterion
#print axioms SpinGap.Pilot.Criterion.limit_gap
#print axioms SpinGap.Pilot.Criterion.limit_operator
#print axioms SpinGap.Pilot.Criterion.Inputs.gap
#print axioms SpinGap.Pilot.Criterion.Inputs.edges
