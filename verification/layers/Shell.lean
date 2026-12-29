module

public import ShellMain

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
open SpinGap.Pilot.Shell SpinGap.FreeScalar
open Flux (Ix)
variable {m b : ℝ} (hm : 0 < m) {f g : SpaceTest} {B : L} {T : Ix → Ix → L}
    {J : Finset L} {p : Words L}

example (x : Pair) : (2*m)^2 ≤ Last.square (two m x) := pair_floor hm x

example (q : H4) (i : Ix) : response q (partialLast i f) =
    -Complex.I * response q f * (KL.lower (mom q) i : ℂ) := response_partial _ _ _

example (i j : Ix) : Integrable (fun x => ‖vertexMode m i j f x‖^2)
    ((Shell.shell m).prod (Shell.shell m)) := (mode_rapid _ _ _ _).squared _

example : massSupport ((pairMeasure m).map (restMass m)) = Ici (2*m) := mass_continuum hm
example : massSupport ((pairMeasure m).map (sumE m)) = Ici (2*m) := energy_continuum hm

example (hm' : 2*m < b) :
    ∃ x, restMass m x = b ∧ sumE m x = b ∧ amplitude m x ≠ 0 := active_at hm hm'

variable (s : ScalarForm W m B) (t : TensorForm W m T)
    (h : Conditions W R) (c : W.Covariant R) (h₀ : Basic W R)
    (ht : ∀ i j, W.A (T i j) = T i j)

example {U : Set H4} (hf : WaveTest U f) :
    Particle W m [(B,f)] := s.local_test hm hf

example (e : Particle W m p) :
    SpectralZero (W.coefficient p p) (energyWindow b) ↔ b ≤ m := e.cut c hm _

example : probeCoefficient W.W shiftTest T =
    charFun ((pairMeasure m).map (two m)) := t.probe_law ht

example : probeSupport W.W shiftTest T = Ici (2*m) := t.continuum c ht hm

example (hb : 0 < b) : ScalarThreshold W.W shiftTest T b ↔ b ≤ 2*m :=
  t.threshold c ht hm hb

example (l k : Words L) :
    (m : ℂ)^2 * W.W (l ++ (B,f)::k) + (∑ i, (Polarization.sign i : ℂ) *
      W.W (l ++ (B,partialLast i (partialLast i f))::k)) = 0 :=
  s.klein_gordon h₀ f l k

example (i j : Ix) (l k : Words L) :
    W.W (l ++ (T i j,f)::k) = W.W (l ++ (T j i,f)::k) :=
  t.symmetric_words hm h₀ i j f l k

example (j : Ix) (l k : Words L) :
    ∑ i, (Polarization.sign i : ℂ) * W.W (l ++ (T i j,partialLast i f)::k) = 0 :=
  t.conserved_words h₀ j f l k

example (i j : Ix) : W.kernel [(B,f)] [(T i j,g)] = 0 := mixed_zero h s t hm i j f g

example : W.W [(B,f)] = 0 := s.centered h hm _
example (i j : Ix) : W.W [(T i j,g)] = 0 := t.centered h hm i j _

example : (physical h).J.projection (surface m) (ket W [(B,f)]) = ket W [(B,f)] :=
  s.on_surface h _

example : (physical h).J.projection {q | q 3 = m} (ket W [(B,f)]) = 0 := s.no_rest_atom h f

variable (C : Reconstruction.Components W R r) (A : Current W R)
    (a : TensorForm W m A.T) (P : Probes D)
    (hg : Submodule.span ℂ (J : Set L) = ⊤)
    (hc : ∀ i ∈ J, ChargeCheck W (A.T 0 0) i P.q.test P.f)

example : Normalized W R A.T J ↔ ∀ i ∈ J, ChargeCheck W (A.T 0 0) i P.q.test P.f :=
  normalization_iff h A a hm P

example (hD : 0 < D) : evaluate (W.W ∘ questions P W.A A.T J) = 0 ↔
    (∀ i ∈ J, ChargeCheck W (A.T 0 0) i P.q.test P.f) ∧ D ≤ 2*m :=
  table_iff h A a hm P hD

example : Edges W A.T m (2*m) :=
  (Shell.saturation h C A a hm P hg s hc).1

example : IsGreatest {r : ℝ | ∀ b : ℝ, 0 < b → ScalarThreshold W.W shiftTest A.T b →
    r*b ∈ energyTests (fun l => W.coefficient l l)} (1/2) :=
  (Shell.saturation h C A a hm P hg s hc).2.2

example : ∃ H : W.Hilbert →ₗ.[ℂ] W.Hilbert, Generates (physical h) H ∧ IsSelfAdjoint H ∧
    reducedSpectrum H (physical h).o = {z | z.im = 0 ∧ m ≤ z.re} := by
  obtain ⟨_,_,_,H,⟨hh,hs,_,he,_⟩,_⟩ := exact_spectrum h C A a hm P hg s hc
  exact ⟨H,hh,hs,he⟩

#print axioms SpinGap.Pilot.Shell.square_point
#print axioms SpinGap.Pilot.Shell.square_two
#print axioms SpinGap.Pilot.Shell.lower_point
#print axioms SpinGap.Pilot.Shell.lower_two
#print axioms SpinGap.Pilot.Shell.pair_floor
#print axioms SpinGap.Pilot.Shell.energy_cut
#print axioms SpinGap.Pilot.Shell.pair_cut
#print axioms SpinGap.Pilot.Shell.Particle.cut
#print axioms SpinGap.Pilot.Shell.Particle.variance
#print axioms SpinGap.Pilot.Shell.Particle.exact_edges
#print axioms SpinGap.Pilot.Shell.Pairs.threshold
#print axioms SpinGap.Pilot.Shell.response_smear
#print axioms SpinGap.Pilot.Shell.response_partial
#print axioms SpinGap.Pilot.Shell.response_pulse
#print axioms SpinGap.Pilot.Shell.response_adj
#print axioms SpinGap.Pilot.Shell.shell_bound
#print axioms SpinGap.Pilot.Shell.shell_open
#print axioms SpinGap.Pilot.Shell.prod_growth
#print axioms SpinGap.Pilot.Shell.Rapid.integrable
#print axioms SpinGap.Pilot.Shell.Rapid.pull
#print axioms SpinGap.Pilot.Shell.Rapid.times
#print axioms SpinGap.Pilot.Shell.Rapid.tensor
#print axioms SpinGap.Pilot.Shell.norm_energy
#print axioms SpinGap.Pilot.Shell.energy_upper
#print axioms SpinGap.Pilot.Shell.point_rapid
#print axioms SpinGap.Pilot.Shell.two_rapid
#print axioms SpinGap.Pilot.Shell.vertex_growth
#print axioms SpinGap.Pilot.Shell.Rapid.finite
#print axioms SpinGap.Pilot.Shell.weighted_char
#print axioms SpinGap.Pilot.Shell.mode_rapid
#print axioms SpinGap.Pilot.Shell.ScalarForm.particle
#print axioms SpinGap.Pilot.Shell.ScalarForm.heat
#print axioms SpinGap.Pilot.Shell.ScalarForm.local_test
#print axioms SpinGap.Pilot.Shell.amplitude_eq
#print axioms SpinGap.Pilot.Shell.TensorForm.probe_law
#print axioms SpinGap.Pilot.Shell.TensorForm.pairs
#print axioms SpinGap.Pilot.Shell.active_at
#print axioms SpinGap.Pilot.Shell.weighted_open
#print axioms SpinGap.Pilot.Shell.mass_continuum
#print axioms SpinGap.Pilot.Shell.energy_continuum
#print axioms SpinGap.Pilot.Shell.TensorForm.continuum
#print axioms SpinGap.Pilot.Shell.TensorForm.threshold
#print axioms SpinGap.Pilot.Shell.null_combination
#print axioms SpinGap.Pilot.Shell.TensorForm.symmetric
#print axioms SpinGap.Pilot.Shell.mode_conserved
#print axioms SpinGap.Pilot.Shell.TensorForm.conserved
#print axioms SpinGap.Pilot.Shell.all_slots
#print axioms SpinGap.Pilot.Shell.TensorForm.symmetric_words
#print axioms SpinGap.Pilot.Shell.TensorForm.conserved_words
#print axioms SpinGap.Pilot.Shell.kg_scalar
#print axioms SpinGap.Pilot.Shell.ScalarForm.kg_norm
#print axioms SpinGap.Pilot.Shell.ScalarForm.klein_gordon
#print axioms SpinGap.Pilot.Shell.ScalarForm.diagonal
#print axioms SpinGap.Pilot.Shell.TensorForm.diagonal
#print axioms SpinGap.Pilot.Shell.TensorForm.probe_diagonal
#print axioms SpinGap.Pilot.Shell.TensorForm.probe_mass
#print axioms SpinGap.Pilot.Shell.fixed_projection
#print axioms SpinGap.Pilot.Shell.ScalarForm.on_surface
#print axioms SpinGap.Pilot.Shell.TensorForm.off_surface
#print axioms SpinGap.Pilot.Shell.mixed_zero
#print axioms SpinGap.Pilot.Shell.ScalarForm.centered
#print axioms SpinGap.Pilot.Shell.TensorForm.centered
#print axioms SpinGap.Pilot.Shell.ScalarForm.no_rest_atom
#print axioms SpinGap.Pilot.Shell.operator_saturation
#print axioms SpinGap.Pilot.Shell.upper_constant
#print axioms SpinGap.Pilot.Shell.best_constant
#print axioms SpinGap.Pilot.Shell.normalization_iff
#print axioms SpinGap.Pilot.Shell.table_iff
#print axioms SpinGap.Pilot.Shell.saturation
#print axioms SpinGap.Pilot.Shell.exact_spectrum
