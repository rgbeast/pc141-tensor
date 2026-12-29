module

public import LimitsMain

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


open SpinGap.Pilot.Reeh SpinGap.Pilot.Criterion SpinGap.Pilot.Limits
open Reconstruction.Functionals
variable {U S : Set H4} {f g : SpaceTest} {J : Finset L} {N : ℕ}
    {X : ℕ → Functionals L} {A : L →ₛₗ[starRingEnd ℂ] L} {w : Words L → ℂ}
    {K : Kinematics A R r} {P : Probes D}

example {F : ℕ → SpaceTest →L[ℂ] ℂ} {c : SpaceTest → ℂ}
    (hc : ∀ g, Tendsto (fun n => F n g) atTop (𝓝 (c g))) : Continuous c :=
  continuous_limit hc

variable (h : Approaches X A w) (hs : ∀ n, Stationary (X n))

include h in
example : KernelPositive (fun p q => w (dagger A p ++ q)) := h.positive

include h in
example : ∃ Y : Functionals L, Y.W = w ∧ Y.A = A := ⟨h.limit,rfl,rfl⟩

include h in
example (hr : ∀ n, (X n).Covariant R) (hl : ∀ n, (X n).Local) :
    h.limit.Covariant R ∧ h.limit.Local := ⟨h.covariant hr,h.locality hl⟩

include h hs in
example (p : Words L) (he : ∃ᶠ n in atTop, SpectralZero ((X n).coefficient p p) S) :
    SpectralZero (h.limit.coefficient p p) S := h.diagonal_often hs p he

include h hs in
example (p : Words L) (r : ℝ) :
    Tendsto (fun n => avg (X n) p r) atTop (𝓝 (avg h.limit p r)) := h.avg_limit hs p r

include h hs in
example (ho : IsOpen S) (h₀ : (0:H4) ∈ S)
    (he : ∃ᶠ n in atTop, Conditions (X n) R ∧
      ∀ p, SpectralZero ((X n).coefficient p p) (S \ {0})) :
    Conditions h.limit R ∧ ∀ p, SpectralZero (h.limit.coefficient p p) (S \ {0}) :=
  h.isolated hs ho h₀ he

variable (hu : IsOpen U) (hne : U.Nonempty) (hg : Submodule.span ℂ (J : Set L) = ⊤)
    (hf : Mask futureSetᶜ f) (s : Scheme X A K J U N f P)

include h hs hu hne hg in
example (b : Basic h.limit R) :
    TightVacuum X (J : Set L) U N ↔ Conditions h.limit R :=
  h.simple_iff hs b hu hne hg N

include h hs hu hne hg hf in
example : Limits.Tests X A R (J : Set L) U N f ↔ Conditions h.limit R :=
  h.tests_iff hs hg N hf hu hne

include h hs hu hne hg hf in
example {K : Kinematics A R r} :
    Scheme X A K J U N f P ↔ Conditions h.limit R ∧
      Normalized h.limit R K.T J ∧ ScalarThreshold w shiftTest K.T D :=
  h.scheme_iff hs K hu hne hg N hf P

include h hs hu hne hg hf s in
example {z : ℕ → H4} (hz : Escapes atTop z) (p q : Words L) :
    Tendsto (fun i => w (dagger A p ++ shiftWord (z i) q))
      atTop (𝓝 (conj (w p) * w q)) := s.cluster h hs hu hne hg hf hz p q

include h hs hu hne hg hf s in
example (hD : 0 < D) (p q : Words L) :
    SpectralZero (fun x => w (dagger A p ++ shiftWord x q)) (lowMass (D/2)) ∧
    SpectralZero (fun x => w (dagger A p ++ shiftWord x q)) (energyWindow (D/2)) :=
  s.gap h hs hu hne hg hf hD p q

include h hs hu hne hg hf s in
example : ∃ c : Conditions h.limit R, ∃ B : TensorData h.limit R, B.T = K.T ∧
    (Functionals.components c (K.components rfl)).family.EquationOne
      (Functionals.stress c B).tensor (-1) := s.ward h hs hu hne hg hf

include h hs hu hne hg hf s in
example (hD : 0 < D) :
    ∃ c : Conditions h.limit R,
    (physical c).J.projection (lowMass (D/2)) = 0 ∧
    (physical c).J.projection (energyWindow (D/2)) = 0 ∧
    (∃! H : h.limit.Hilbert →ₗ.[ℂ] h.limit.Hilbert, Generates (physical c) H ∧ IsSelfAdjoint H ∧
      (∀ z ∈ reducedSpectrum H (physical c).o, z.im = 0 ∧ D/2 ≤ z.re)) ∧
    (∀ u : h.limit.Hilbert, ⟪(physical c).o.Ω,u⟫_ℂ = 0 → ∀ t : ℝ, 0 ≤ t →
      ‖System.heatOp (physical c) t u‖ ≤ Real.exp (-(D/2*t)) * ‖u‖) :=
  s.operator_gap h hs hu hne hg hf hD

include h hs hu hne hg hf s in
example (he : ∃ p : Words L, w (dagger A p ++ p) ≠ conj (w p) * w p) :
    ∃ m Δ : ℝ, energyCuts h.limit (J : Set L) U N = Iic m ∧
      spinCuts h.limit A K.T J = Iic Δ ∧ IsLeast (probeSupport w shiftTest K.T) Δ ∧
      0 ≤ m ∧ m ≤ Δ ∧ Δ ≤ 2*m ∧ (0 < m ↔ 0 < Δ) := s.edges h hs hu hne hg hf he

variable {d m : ℕ → ℝ} (hc : ∀ n, Certified (X n) R K.T J (d n))

include h hs hg in
example {K : Kinematics A R r} (hD : 0 < D)
    (he : ∀ b : ℝ, 0 < b → b < D → ∃ᶠ n in atTop, Certified (X n) R K.T J b) :
    Certified h.limit R K.T J D := h.transfer hs K hg hD he

include h hg hc in
example (hd : ∀ n, 0 ≤ d n) (hD : 0 < D) (hb : D ≤ limsup d atTop) :
    Certified h.limit R K.T J D := h.positive_limsup K hg hc hd hD hb

include h hg hc in
example (hd : ∀ n, 0 ≤ d n) (hD : 0 < D) (hb : D ≤ limsup d atTop)
    (p q : Words L) :
    SpectralZero (fun x => w (dagger A p ++ shiftWord x q)) (lowMass (D/2)) ∧
    SpectralZero (fun x => w (dagger A p ++ shiftWord x q)) (energyWindow (D/2)) :=
  h.limsup_gap K hg hc hd hD hb p q

include h hg in
example {K : Kinematics A R r} (ht : ∀ n, Conditions (X n) R ∧ Normalized (X n) R K.T J)
    (hn : ∀ n, Edges (X n) K.T (m n) (d n)) (he : h.limit.Excited) (hD : 0 < limsup d atTop) :
    Conditions h.limit R ∧ Normalized h.limit R K.T J ∧
    ∃ M₀ Δ : ℝ, Edges h.limit K.T M₀ Δ ∧ limsup m atTop ≤ M₀ ∧
      limsup d atTop ≤ Δ ∧ limsup d atTop / 2 ≤ M₀ :=
  h.inherited_edges K hg ht hn he hD

include h hg hc in
example (hd : ∀ b : ℝ, ∃ᶠ n in atTop, b < d n) (p q : Words L) :
    w (p ++ q) = w p * w q := h.factorizes K hg hc hd p q

include h hg hc in
example (he : ∃ p q, w (p ++ q) ≠ w p * w q) : ∃ b : ℝ, ∀ᶠ n in atTop, d n ≤ b :=
  h.bounded_above K hg hc he

#print axioms SpinGap.Pilot.Limits.bounded
#print axioms SpinGap.Pilot.Limits.uniform_at_zero
#print axioms SpinGap.Pilot.Limits.continuous_limit
#print axioms SpinGap.Pilot.Limits.Approaches.insertion
#print axioms SpinGap.Pilot.Limits.form_limit
#print axioms SpinGap.Pilot.Limits.positive_limit
#print axioms SpinGap.Pilot.Limits.Approaches.positive
#print axioms SpinGap.Pilot.Limits.Approaches.coefficient
#print axioms SpinGap.Pilot.Limits.Approaches.covariant_of
#print axioms SpinGap.Pilot.Limits.Approaches.local_of
#print axioms SpinGap.Pilot.Limits.stationary_bound
#print axioms SpinGap.Pilot.Limits.Approaches.uniform
#print axioms SpinGap.Pilot.Limits.integral_limit
#print axioms SpinGap.Pilot.Limits.spectral_limit
#print axioms SpinGap.Pilot.Limits.Approaches.diagonal_zero
#print axioms SpinGap.Pilot.Limits.Approaches.connected_limit
#print axioms SpinGap.Pilot.Limits.Approaches.connected_zero
#print axioms SpinGap.Pilot.Limits.connected_pair
#print axioms SpinGap.Pilot.Limits.vacuum_projection
#print axioms SpinGap.Pilot.Limits.connected_simple
#print axioms SpinGap.Pilot.Limits.singleton_zero
#print axioms SpinGap.Pilot.Limits.subtract
#print axioms SpinGap.Pilot.Limits.remove_vacuum
#print axioms SpinGap.Pilot.Limits.patch_connected
#print axioms SpinGap.Pilot.Limits.restore
#print axioms SpinGap.Pilot.Limits.connected_iff
#print axioms SpinGap.Pilot.Limits.quiet_iff
#print axioms SpinGap.Pilot.Limits.two_tests
#print axioms SpinGap.Pilot.Limits.atom_bound
#print axioms SpinGap.Pilot.Limits.limit_average
#print axioms SpinGap.Pilot.Limits.Approaches.avg_limit
#print axioms SpinGap.Pilot.Limits.atom_iff
#print axioms SpinGap.Pilot.Limits.no_atom_test
#print axioms SpinGap.Pilot.Limits.no_atom_simple
#print axioms SpinGap.Pilot.Limits.Approaches.simple_iff
#print axioms SpinGap.Pilot.Limits.Approaches.forward_iff
#print axioms SpinGap.Pilot.Limits.Approaches.tests_iff
#print axioms SpinGap.Pilot.Limits.Approaches.scores
#print axioms SpinGap.Pilot.Limits.Approaches.scores_iff
#print axioms SpinGap.Pilot.Limits.Approaches.scheme_iff
#print axioms SpinGap.Pilot.Limits.Scheme.conditions
#print axioms SpinGap.Pilot.Limits.Scheme.threshold
#print axioms SpinGap.Pilot.Limits.Scheme.normalization
#print axioms SpinGap.Pilot.Limits.Scheme.cluster
#print axioms SpinGap.Pilot.Limits.Scheme.gap
#print axioms SpinGap.Pilot.Limits.Scheme.ward
#print axioms SpinGap.Pilot.Limits.Scheme.operator_gap
#print axioms SpinGap.Pilot.Limits.Scheme.edges
#print axioms SpinGap.Pilot.Limits.spectral_frequent
#print axioms SpinGap.Pilot.Limits.Approaches.basic
#print axioms SpinGap.Pilot.Limits.Approaches.isolated
#print axioms SpinGap.Pilot.Limits.endpoint
#print axioms SpinGap.Pilot.Limits.certified_iff
#print axioms SpinGap.Pilot.Limits.Certified.gap
#print axioms SpinGap.Pilot.Limits.Approaches.frequent_conditions
#print axioms SpinGap.Pilot.Limits.Approaches.frequent
#print axioms SpinGap.Pilot.Limits.Approaches.transfer
#print axioms SpinGap.Pilot.Limits.Approaches.variable_threshold
#print axioms SpinGap.Pilot.Limits.edges_of
#print axioms SpinGap.Pilot.Limits.Approaches.energy_upper
#print axioms SpinGap.Pilot.Limits.Approaches.spin_upper
#print axioms SpinGap.Pilot.Limits.Approaches.semicontinuity
#print axioms SpinGap.Pilot.Limits.Approaches.positive_limsup
#print axioms SpinGap.Pilot.Limits.Approaches.inherited_edges
#print axioms SpinGap.Pilot.Limits.Approaches.unbounded
#print axioms SpinGap.Pilot.Limits.no_variance
#print axioms SpinGap.Pilot.Limits.Approaches.limsup_gap
#print axioms SpinGap.Pilot.Limits.Approaches.limsup_operator
#print axioms SpinGap.Pilot.Limits.Approaches.factorizes
#print axioms SpinGap.Pilot.Limits.Approaches.bounded_above
