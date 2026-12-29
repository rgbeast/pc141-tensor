module

public import ShellOptimal

@[expose] public section

/-! Saturation from the two ordinary Gram kernels and a single local
commutator norm per spanning label. Existence of a theory realizing the
kernels and these charge tests is a separate question. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Shell
open Profile Last Last.Bochner
open Spectrum Pairing FreeScalar
open Flux (Ix)
open Polarization (mass2 mass2_eq)
variable {m b : ℝ}
open Reconstruction Wightman Wightman.FieldsOn
open Reeh Criterion Reconstruction.Functionals
open Corr (SpaceTest)
variable {L : Type} [AddCommGroup L] [Module ℂ L] {W : Functionals L}
    {R : Labels L} {T : Ix → Ix → L} {p : Words L} {J : Finset L}
    {Tag : Type} {rank : Tag → ℕ}
variable {B : L} {f g : SpaceTest} {i j : Ix}
open Diagonal
variable {D : ℝ}

open ChargeBoundary

variable (h : Conditions W R) (C : Reconstruction.Components W R rank) (A : Current W R)
    (t : TensorForm W m A.T) (hm : 0 < m) (P : Probes D)
    (hg : Submodule.span ℂ (J : Set L) = ⊤) (s : ScalarForm W m B)
    (hc : ∀ i ∈ J, ChargeCheck W (A.T 0 0) i P.q.test P.f)
include h t hm

theorem normalization_iff : Normalized W R A.T J ↔
    ∀ i ∈ J, ChargeCheck W (A.T 0 0) i P.q.test P.f := by
  rw [← A.exact_criterion h P.pos P.fits P.bump,residual_zero]
  exact ⟨fun v => v.2.2,fun hc => ⟨t.symmetric hm _,t.conserved _,hc⟩⟩

theorem table_iff (hD : 0 < D) :
    evaluate (W.W ∘ questions P W.A A.T J) = 0 ↔
      (∀ i ∈ J, ChargeCheck W (A.T 0 0) i P.q.test P.f) ∧ D ≤ 2*m := by
  rw [finite_criterion P h A,normalization_iff h A t hm P,t.threshold h.covariant A.real hm hD]

include C hg s hc

theorem saturation : Limits.Edges W A.T m (2*m) ∧
    probeSupport W.W shiftTest A.T = Ici (2*m) ∧
    IsGreatest {r : ℝ | ∀ b : ℝ, 0 < b → ScalarThreshold W.W shiftTest A.T b →
      r*b ∈ energyTests (fun l => W.coefficient l l)} (1/2) := by
  have e := s.local_test hm P.bump
  have z := t.pairs A.real
  have hn := (normalization_iff h A t hm P).mpr hc
  exact ⟨e.exact_edges hm h C hg hn z,t.continuum h.covariant A.real hm,
    best_constant h C hg hn hm e z⟩

theorem exact_spectrum :
    ∃ K : TensorData W R, K.T = A.T ∧
      (Functionals.stress h K).massLaw = (pairMeasure m).map (restMass m) ∧
      ∃! H : W.Hilbert →ₗ.[ℂ] W.Hilbert, Generates (physical h) H ∧ IsSelfAdjoint H ∧
        energyTests (fun l => W.coefficient l l) = Iic m ∧
        reducedSpectrum H (physical h).o = {w | w.im = 0 ∧ m ≤ w.re} ∧
        IsLeast (probeSupport W.W shiftTest K.T) (2*m) ∧
        (∀ b : ℝ, 0 < b → (ScalarThreshold W.W shiftTest K.T b ↔ b ≤ 2*m)) ∧
        (Functionals.stress h K).probe ≠ 0 ∧
        Tendsto (fun a => -Real.log ((Functionals.stress h K).tensor.signal a) / a)
          atTop (𝓝 (2*m)) := by
  let K := t.stress A hm ⟨h.covariant,h.locality,h.forward⟩
  have hq (i) (hi : i ∈ J) : ScalarCharge W.W (K.T 0 0) i :=
    (charge_iff h K P.pos P.fits P.bump i).mp (hc i hi)
  exact ⟨K,rfl,t.probe_mass h K,operator_saturation h C K hg hq hm
    (s.local_test hm P.bump) (t.pairs A.real)⟩

end SpinGap.Pilot.Shell
