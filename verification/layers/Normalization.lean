module

public import NormalizationMain

@[expose] public section

/-! Independent signatures for normalization, sharpness and the full support envelope. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
open SpinGap SpinGap.Pilot SpinGap.Pilot.Last SpinGap.Pilot.Reconstruction
open SpinGap.Pilot.Shell SpinGap.Pilot.Fock
open Corr (SpaceTest)
open Flux (Ix)
open Wightman Wightman.FieldsOn Normalization Last.Bochner
open Covariance (labels generators)
open Reeh (Window Inside)
open ChargeBoundary (NearZero)
open FreeScalar (energy)
open Diagonal
variable {m : ℝ} {i j : Ix} {k p : Space3} {x : H4} {n : ℕ}
    {u v w y : Fock.State} {f g : SpaceTest} {c d : Channel} {l r : Words Label}

variable {q : Window} {a D : ℝ} {S U : Set H4} {B : Label} {X : Normalization.Theory}

example (hq : q.b 0 = 1) :
    (∫ z, Normalization.space q z ∂dx) = Complex.ofReal ((2*Real.pi)^3) := space_mass q hq
example (hq : Window.Fits a q) : Window.Fits a (expand q n) := fits hq n
example {F : Space3 → ℂ} (hq : q.b 0 = 1) (hc : Continuous F) (h : ∀ z, ‖F z‖ ≤ a) :
    Tendsto (fun j => sample q j F) atTop (𝓝 (constant * F 0)) := sample_limit hq hc h
example : FreeScalar.vertex m k (-k) 0 0 = 0 := pair_zero _ _
example (hm : 0 < m) (z : ℂ) : (2 * ↑(energy m k) : ℂ)⁻¹ * (z * crossing m 0 0 (k,k)) =
    (energy m k : ℂ) * z := mixed_value hm k z
example (hm : 0 < m) (hq : q.b 0 = 1) (hu : Good u) (hv : Good v) :
    Tendsto (fun j => bracket m u (tensor m 0 0 (expand q j).test v)) atTop
      (𝓝 (bracket m u (energySum m v))) := charge_limit hm hq hu hv
example (hv : Good v) (z : Fock.Momenta) :
    energySum m v z = ↑(Dynamics.momentum m z 3) * v z := energy_apply _ hv.symm _
example (hv : Good v) : Good (energySum m v) := energy_good m hv
example : channel m c (-partialLast 0 f) vacuum =
    fun z => Complex.I * energySum m (channel m c f vacuum) z := channel_time _ _ _
example (hm : 0 < m) (ha : 0 < a) (hq : Window.Fits a q) (hf : Inside (NearZero a) f) :
    Reeh.ChargeCheck (Fock.data m) (T 0 0) (basis c) q.test f := Normalization.check hm ha hq hf c
example (hm : 0 < m) (P : Criterion.Probes D) : Covariance.charges m P := charges hm P
example (hm : 0 < m) : Reeh.Normalized (Fock.data m) labels T generators := normalized hm
example (hm : 0 < m) : ScalarCharge (Fock.data m).W (T 0 0) B := scalar_charge hm _
example (hm : 0 < m) (ha : 0 < a) (hq : Window.Fits a q) (hf : Inside (NearZero a) f) :
    Complex.I * ((Fock.data m).W (l ++ (T 0 0,q.test)::(B,f)::r) -
      (Fock.data m).W (l ++ (B,f)::(T 0 0,q.test)::r)) =
    (Fock.data m).W (l ++ (B,-partialLast 0 f)::r) := translation_law hm ha hq hf _ _ _
example (hm : 0 < m) :
    (Functionals.components (Locality.conditions hm) (Covariance.multiplet m)).family.EquationOne
      (Functionals.stress (Locality.conditions hm) (Locality.stress hm)).tensor (-1) := ward hm
example (hm : 0 < m) (hD : 0 < D) (P : Criterion.Probes D) :
    Criterion.evaluate ((Fock.data m).W ∘ Criterion.questions P (Fock.data m).A T generators) = 0
    ↔ D ≤ 2*m := score hm hD P _
example : Fintype.card (Criterion.Index generators) = 285 := entries
example (hm : 0 < m) :
    ∃! H : (Fock.data m).Hilbert →ₗ.[ℂ] (Fock.data m).Hilbert,
      Generates (Covariance.system hm) H ∧ IsSelfAdjoint H ∧
      energyTests (fun l => (Fock.data m).coefficient l l) = Iic m ∧
      reducedSpectrum H (Covariance.system hm).o = {w | w.im = 0 ∧ m ≤ w.re} ∧
      IsLeast (probeSupport (Fock.data m).W shiftTest T) (2*m) ∧
      (∀ b : ℝ, 0 < b → (ScalarThreshold (Fock.data m).W shiftTest T b ↔ b ≤ 2*m)) ∧
      (Functionals.stress (Locality.conditions hm) (Locality.stress hm)).probe ≠ 0 ∧
      Tendsto (fun a => -Real.log ((Functionals.stress (Locality.conditions hm)
      (Locality.stress hm)).tensor.signal a) / a) atTop (𝓝 (2*m)) := saturation hm
example (hD : 0 < D) (ht : X.Passes D) :
    X.support ⊆ {p : H4 | p = 0 ∨ (0 ≤ p 3 ∧ (D/2)^2 ≤ Last.square p)} :=
  Normalization.Theory.bound hD ht
example (hD : 0 < D) :
    (⋃ X : Normalization.Theory, ⋃ (_ : X.Passes D), X.support) = allowed D := support_union hD
example (hD : 0 < D) (hs : IsOpen S) :
    (∀ X : Normalization.Theory, X.Passes D → X.system.J.projection S = 0) ↔
    Disjoint S (allowed D) := universal hD hs
example (hD : 0 < D) :
    {b : ℝ | ∀ X : Normalization.Theory, X.Passes D → b ∈ Limits.cuts X.W} = Iic (D/2) :=
  energy_bounds hD
example : IsGreatest {r : ℝ | ∀ (D : ℝ), 0 < D → ∀ X : Normalization.Theory,
    X.Passes D → r*D ∈ Limits.cuts X.W} (1/2) := optimal
example (hu : IsOpen U) (hne : U.Nonempty) :
    ∃ f : SpaceTest, Inside U f ∧ ∀ D : ℝ, 0 < D → ∀ p ∈ allowed D, p ≠ 0 →
      ∃ m : ℝ, ∃ hm : 0 < m, (Normalization.Theory.free hm).Passes D ∧
        ∀ S : Set H4, IsOpen S → p ∈ S → ¬ SpectralZero (scalarTest m f) S :=
  sharp_local hu hne
example (hD : 0 < D) (hs : IsOpen S) (hu : IsOpen U) (hne : U.Nonempty) :
    (∀ X : Normalization.Theory, X.Passes D → ∀ p ∈ Reeh.selected X.G U n,
        SpectralZero (Limits.connected X.W p) S) ↔
      Disjoint S {p : H4 | 0 ≤ p 3 ∧ (D/2)^2 ≤ Last.square p} := universal_patch hD hs hu hne n

#print axioms SpinGap.Pilot.Normalization.osc_cont
#print axioms SpinGap.Pilot.Normalization.osc_norm
#print axioms SpinGap.Pilot.Normalization.osc_add
#print axioms SpinGap.Pilot.Normalization.time_profile
#print axioms SpinGap.Pilot.Normalization.time_bound
#print axioms SpinGap.Pilot.Normalization.time_cont
#print axioms SpinGap.Pilot.Normalization.time_zero
#print axioms SpinGap.Pilot.Normalization.pos_measure
#print axioms SpinGap.Pilot.Normalization.wave_pos
#print axioms SpinGap.Pilot.Normalization.response_window
#print axioms SpinGap.Pilot.Normalization.profile_at
#print axioms SpinGap.Pilot.Normalization.space_inverse
#print axioms SpinGap.Pilot.Normalization.space_coordinates
#print axioms SpinGap.Pilot.Normalization.space_cont
#print axioms SpinGap.Pilot.Normalization.space_int
#print axioms SpinGap.Pilot.Normalization.profile_int
#print axioms SpinGap.Pilot.Normalization.space_mass
#print axioms SpinGap.Pilot.Normalization.radius_one
#print axioms SpinGap.Pilot.Normalization.radius_pos
#print axioms SpinGap.Pilot.Normalization.fits
#print axioms SpinGap.Pilot.Normalization.center
#print axioms SpinGap.Pilot.Normalization.contracted
#print axioms SpinGap.Pilot.Normalization.dual_space
#print axioms SpinGap.Pilot.Normalization.cancel_volume
#print axioms SpinGap.Pilot.Normalization.sample_bound
#print axioms SpinGap.Pilot.Normalization.sample_limit
#print axioms SpinGap.Pilot.Normalization.constant_weight
#print axioms SpinGap.Pilot.Normalization.weight_le
#print axioms SpinGap.Pilot.Normalization.Chart.average_eq
#print axioms SpinGap.Pilot.Normalization.mass_nonneg
#print axioms SpinGap.Pilot.Normalization.envelope_nonneg
#print axioms SpinGap.Pilot.Normalization.slice_le
#print axioms SpinGap.Pilot.Normalization.Chart.slice_cont
#print axioms SpinGap.Pilot.Normalization.Chart.average_cont
#print axioms SpinGap.Pilot.Normalization.Chart.average_limit
#print axioms SpinGap.Pilot.Normalization.Chart.average_majorant
#print axioms SpinGap.Pilot.Normalization.Chart.limit
#print axioms SpinGap.Pilot.Normalization.Chart.vertex_limit
#print axioms SpinGap.Pilot.Normalization.energy_neg
#print axioms SpinGap.Pilot.Normalization.pair_zero
#print axioms SpinGap.Pilot.Normalization.mixed_value
#print axioms SpinGap.Pilot.Normalization.out_limit
#print axioms SpinGap.Pilot.Normalization.in_limit
#print axioms SpinGap.Pilot.Normalization.mixed_limit
#print axioms SpinGap.Pilot.Normalization.energy_fast
#print axioms SpinGap.Pilot.Normalization.bracket_energy
#print axioms SpinGap.Pilot.Normalization.charge_limit
#print axioms SpinGap.Pilot.Normalization.empty_energy
#print axioms SpinGap.Pilot.Normalization.empty_limit
#print axioms SpinGap.Pilot.Normalization.sum_lines
#print axioms SpinGap.Pilot.Normalization.energy_apply
#print axioms SpinGap.Pilot.Normalization.energy_good
#print axioms SpinGap.Pilot.Normalization.scalar_time
#print axioms SpinGap.Pilot.Normalization.tensor_time
#print axioms SpinGap.Pilot.Normalization.vacuum_short
#print axioms SpinGap.Pilot.Normalization.field_short
#print axioms SpinGap.Pilot.Normalization.tensor_short
#print axioms SpinGap.Pilot.Normalization.scalar_vacuum_time
#print axioms SpinGap.Pilot.Normalization.tensor_vacuum_time
#print axioms SpinGap.Pilot.Normalization.channel_time
#print axioms SpinGap.Pilot.Normalization.error_limit
#print axioms SpinGap.Pilot.Normalization.error_apply
#print axioms SpinGap.Pilot.Normalization.replace
#print axioms SpinGap.Pilot.Normalization.check
#print axioms SpinGap.Pilot.Normalization.charges
#print axioms SpinGap.Pilot.Normalization.normalized
#print axioms SpinGap.Pilot.Normalization.basis_charge
#print axioms SpinGap.Pilot.Normalization.commutator
#print axioms SpinGap.Pilot.Normalization.scalar_charge
#print axioms SpinGap.Pilot.Normalization.normalized_any
#print axioms SpinGap.Pilot.Normalization.translation_law
#print axioms SpinGap.Pilot.Normalization.ward
#print axioms SpinGap.Pilot.Normalization.score
#print axioms SpinGap.Pilot.Normalization.strict_score
#print axioms SpinGap.Pilot.Normalization.basis_injective
#print axioms SpinGap.Pilot.Normalization.generator_count
#print axioms SpinGap.Pilot.Normalization.entries
#print axioms SpinGap.Pilot.Normalization.saturation
#print axioms SpinGap.Pilot.Normalization.Theory.free_passes
#print axioms SpinGap.Pilot.Normalization.Theory.free_support
#print axioms SpinGap.Pilot.Normalization.allowed_closed
#print axioms SpinGap.Pilot.Normalization.Theory.silent_iff
#print axioms SpinGap.Pilot.Normalization.Theory.projection
#print axioms SpinGap.Pilot.Normalization.Theory.bound
#print axioms SpinGap.Pilot.Normalization.on_shell
#print axioms SpinGap.Pilot.Normalization.attained
#print axioms SpinGap.Pilot.Normalization.support_union
#print axioms SpinGap.Pilot.Normalization.universal
#print axioms SpinGap.Pilot.Normalization.universal_words
#print axioms SpinGap.Pilot.Normalization.energy_bounds
#print axioms SpinGap.Pilot.Normalization.optimal
#print axioms SpinGap.Pilot.Normalization.exact_scale
#print axioms SpinGap.Pilot.Normalization.local_probe
#print axioms SpinGap.Pilot.Normalization.scalarTest_eq
#print axioms SpinGap.Pilot.Normalization.sees_point
#print axioms SpinGap.Pilot.Normalization.sharp_local
#print axioms SpinGap.Pilot.Normalization.Theory.patch_iff
#print axioms SpinGap.Pilot.Normalization.universal_patch
#print axioms SpinGap.Pilot.Normalization.realization
