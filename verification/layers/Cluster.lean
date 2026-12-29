module

public import ClustMain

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

example (s : WordSystem M V)
    (hz : Tendsto (fun i => ‖Last.spatial (x i)‖ - |x i 3|) atTop atTop)
    (u v : E) : Tendsto (fun i => ⟪u,M.shift (x i) v⟫_ℂ) atTop
      (𝓝 ⟪s.P u,v⟫_ℂ) := s.limit hz u v

example (s : WordSystem M V) (h : WordSystem.Simple M V)
    (hz : Escapes atTop x) (u v : E) :
    Tendsto (fun i => ⟪u,M.shift (x i) v⟫_ℂ) atTop
      (𝓝 (⟪u,V.vacuum.Ω⟫_ℂ * ⟪V.vacuum.Ω,v⟫_ℂ)) := s.factorization h hz u v

example (s : WordSystem M V) :
    (∀ u : E, (∀ a, M.shift a u = u) → ∃ c : ℂ, c • V.vacuum.Ω = u) ↔
      ∀ p, Compact p → Tendsto (average (W.coefficient p p)) atTop
        (𝓝 (conj (W.W p) * W.W p)) := s.mean_iff

example (s : WordSystem M V) : WordSystem.Simple M V ↔
    ∀ p, Compact p → ∃ y : ℕ → H4, Escapes atTop y ∧
      Tendsto (fun n => W.coefficient p p (y n)) atTop (𝓝 (conj (W.W p) * W.W p)) :=
  s.sparse_iff

example (s : WordSystem M V) : SomeSequence W ↔ Mean W ∧ Sparse W := s.equivalent

example : Conditions W R ↔ Basic W R ∧ (Mean W ∨ Sparse W) := Basic.equivalent

example (h : Basic W R) (a : Mean W ∨ Sparse W) (hz : Escapes atTop x) :
    ∀ p q, Tendsto (fun i => W.coefficient p q (x i)) atTop
      (𝓝 (conj (W.W p) * W.W q)) := h.cluster a hz

example : (samples N).Countable := samples_countable N

example {f : SpaceTest} (hf : f ∈ samples N) :
    HasCompactSupport ⇑f ∧ (∀ x, (f x).im = 0 ∧ 0 ≤ (f x).re) ∧ (∫ x, f x) = 1 :=
  samples_shape hf

example (A : SpaceTest →L[ℂ] ℂ) (h : ∀ f ∈ samples N, A f = 0) (g : SpaceTest) :
    A g = 0 := samples_determine N A h g

example (hg : Submodule.span ℂ G = ⊤) (A : E →L[ℂ] E)
    (ha : ∀ p, Sample G (samples N) p → A (V.ket p) = 0) :
    A = 0 := (samples_determine N).annihilates V hg A ha

example (hg : Submodule.span ℂ G = ⊤) (h : W.Covariant R) {S : Set H4} (hs : IsOpen S) :
    (∀ p, Sample G (samples N) p → SpectralZero (W.coefficient p p) S) ↔
      (∀ p, SpectralZero (W.coefficient p p) S) :=
  (samples_determine N).diagonal hg h hs

example (hg : Submodule.span ℂ G = ⊤) :
    Conditions W R ↔ W.Covariant R ∧ W.Local ∧ Checks W G (samples N) :=
  sampled_conditions hg N

example (hg : Submodule.span ℂ G = ⊤) (h : W.Covariant R)
    (hl : W.Local) (hc : Checks W G (samples N)) (hz : Escapes atTop x) :
    Factor W atTop x := sampled_limit hg h hl hc hz

example (hg : Submodule.span ℂ G = ⊤) (h : W.Covariant R)
    (hl : W.Local) (hc : Checks W G (samples N))
    (C : Reconstruction.Components W R r) (A : TensorData W R)
    (hq : ∀ i ∈ G, ScalarCharge W.W (A.T 0 0) i)
    (hD : 0 < D) (ht : ScalarThreshold W.W shiftTest A.T D) (p q : Words L) :
    SpectralZero (W.coefficient p q) {p | p ≠ 0 ∧ Last.square p < (D/2)^2} ∧
    SpectralZero (W.coefficient p q) {p | p 3 ∈ Ioo 0 (D/2)} :=
  sampled_gap hg h hl hc C A hq hD ht p q

example (hg : Submodule.span ℂ G = ⊤) (h : W.Covariant R)
    (hl : W.Local) (hc : Checks W G (samples N))
    (C : Reconstruction.Components W R r) (A : TensorData W R)
    (hq : ∀ i ∈ G, ScalarCharge W.W (A.T 0 0) i) (he : W.Excited) :
    ∃ m Δ : ℝ, sampledEnergy W G (samples N) = Iic m ∧
      IsLeast (probeSupport W.W shiftTest A.T) Δ ∧
      (∀ b : ℝ, 0 < b → (ScalarThreshold W.W shiftTest A.T b ↔ b ≤ Δ)) ∧
      0 ≤ m ∧ m ≤ Δ ∧ Δ ≤ 2*m ∧ (0 < m ↔ 0 < Δ) :=
  sampled_edges hg h hl hc C A hq he

variable {d : Last.Data E} {B : FieldsOn d L} (C : B.Components r) (h : Compatible B R)
open Original Reconstruction.Functionals

include C in
example (hz : Escapes atTop x) (u v : E) :
    Tendsto (fun i => ⟪u,d.M.shift (x i) v⟫_ℂ) atTop
      (𝓝 (⟪u,d.o.Ω⟫_ℂ * ⟪d.o.Ω,v⟫_ℂ)) := original_limit C hz u v

example (p : Words L) :
    Compatible.identify C ((functionals C).space.vectors.ket p) = B.polynomial p :=
  Compatible.identify_word C p

example {S : Set H4} (hs : MeasurableSet S) (u : (functionals C).Hilbert) :
    Compatible.identify C ((physical (h.conditions C)).J.projection S u) =
      d.J.projection S (Compatible.identify C u) := h.original_projection C hs u

example (A : B.CompactStress) (hd : 0 < D) :
    (Functionals.stress (h.conditions C) (h.stress C A)).tensor.spin.map KL.mass (Ioo 0 D) = 0 ↔
      A.tensor.spin.map KL.mass (Ioo 0 D) = 0 := h.original_spin C A hd

#print axioms SpinGap.Pilot.Cluster.direct
#print axioms SpinGap.Pilot.Cluster.reversed
#print axioms SpinGap.Pilot.Cluster.smooth_limit
#print axioms SpinGap.Pilot.Cluster.uniform
#print axioms SpinGap.Pilot.Cluster.positive_tests
#print axioms SpinGap.Pilot.Cluster.off_origin
#print axioms SpinGap.Pilot.Cluster.fixed_limit
#print axioms SpinGap.Pilot.Cluster.simple_limit
#print axioms SpinGap.Pilot.Cluster.vacuum_cut
#print axioms SpinGap.Pilot.Cluster.Escapes.separate
#print axioms SpinGap.Pilot.Cluster.ray_escapes
#print axioms SpinGap.Pilot.Cluster.swap_blocks
#print axioms SpinGap.Pilot.Cluster.WordSystem.exchange
#print axioms SpinGap.Pilot.Cluster.WordSystem.compact_limit
#print axioms SpinGap.Pilot.Cluster.vary_continuous
#print axioms SpinGap.Pilot.Cluster.span_extend
#print axioms SpinGap.Pilot.Cluster.WordSystem.limit
#print axioms SpinGap.Pilot.Cluster.WordSystem.diagonal_iff
#print axioms SpinGap.Pilot.Cluster.WordSystem.factorization
#print axioms SpinGap.Pilot.Cluster.average_limit
#print axioms SpinGap.Pilot.Cluster.WordSystem.mean_iff
#print axioms SpinGap.Pilot.Cluster.WordSystem.sparse_iff
#print axioms SpinGap.Pilot.Cluster.WordSystem.all_sequences
#print axioms SpinGap.Pilot.Cluster.WordSystem.some_iff
#print axioms SpinGap.Pilot.Cluster.Basic.equivalent
#print axioms SpinGap.Pilot.Cluster.Basic.cluster
#print axioms SpinGap.Pilot.Cluster.Basic.gap
#print axioms SpinGap.Pilot.Cluster.Basic.edges
#print axioms SpinGap.Pilot.Cluster.original_limit
#print axioms SpinGap.Pilot.Cluster.original_words
#print axioms SpinGap.Pilot.Cluster.original_mean
#print axioms SpinGap.Pilot.Cluster.original_sequence
#print axioms SpinGap.Pilot.Cluster.Compatible.invariant
#print axioms SpinGap.Pilot.Cluster.Compatible.identify_word
#print axioms SpinGap.Pilot.Cluster.Compatible.only_map
#print axioms SpinGap.Pilot.Cluster.Compatible.original_field
#print axioms SpinGap.Pilot.Cluster.Compatible.original_group
#print axioms SpinGap.Pilot.Cluster.Compatible.original_projection
#print axioms SpinGap.Pilot.Cluster.Compatible.original_generator
#print axioms SpinGap.Pilot.Cluster.Compatible.original_spin
#print axioms SpinGap.Pilot.Cluster.convolution_swap
#print axioms SpinGap.Pilot.Cluster.smooth_limit_test
#print axioms SpinGap.Pilot.Cluster.samples_countable
#print axioms SpinGap.Pilot.Cluster.samples_shape
#print axioms SpinGap.Pilot.Cluster.samples_determine
#print axioms SpinGap.Pilot.Cluster.Determines.words
#print axioms SpinGap.Pilot.Cluster.Determines.annihilates
#print axioms SpinGap.Pilot.Cluster.Determines.diagonal
#print axioms SpinGap.Pilot.Cluster.WordSystem.sampled_iff
#print axioms SpinGap.Pilot.Cluster.Determines.checks
#print axioms SpinGap.Pilot.Cluster.sampled_conditions
#print axioms SpinGap.Pilot.Cluster.Determines.energy
#print axioms SpinGap.Pilot.Cluster.sampled_limit
#print axioms SpinGap.Pilot.Cluster.sampled_gap
#print axioms SpinGap.Pilot.Cluster.sampled_edges
