module

public import ShellCenter

@[expose] public section

/-! Exact conditional saturation of Stage I in the reconstructed
Hilbert space. The assumptions specify two scalar laws and the charge. -/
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

theorem operator_saturation (h : Conditions W R) (C : Reconstruction.Components W R rank)
    (A : TensorData W R) (hg : Submodule.span ℂ (J : Set L) = ⊤)
    (hc : ∀ i ∈ J, ScalarCharge W.W (A.T 0 0) i) (hm : 0 < m)
    (e : Particle W m p) (z : Pairs W m A.T) :
    ∃! H : W.Hilbert →ₗ.[ℂ] W.Hilbert, Generates (physical h) H ∧
      IsSelfAdjoint H ∧
      energyTests (fun l => W.coefficient l l) = Iic m ∧
      reducedSpectrum H (physical h).o = {w | w.im = 0 ∧ m ≤ w.re} ∧
      IsLeast (probeSupport W.W shiftTest A.T) (2*m) ∧
      (∀ b : ℝ, 0 < b → (ScalarThreshold W.W shiftTest A.T b ↔ b ≤ 2*m)) ∧
      (Functionals.stress h A).probe ≠ 0 ∧
      Tendsto (fun s => -Real.log ((Functionals.stress h A).tensor.signal s) / s)
        atTop (𝓝 (2*m)) := by
  obtain ⟨H,⟨hh,hsa,_⟩,_⟩ := (Functionals.operator_gap h C A hg hc (mul_pos two_pos hm)
    (z.threshold h.covariant hm A.real)).2.2.1
  obtain ⟨a,d,ha,_,hs,hl,hb,hn,h₁,h₂,_,hv,hr⟩ :=
    W.space.vectors.inequality_two h C A hg hc (e.excited hm h.covariant) hh
  obtain ⟨rfl,rfl⟩ := e.pin hm h.covariant z A.real
    (show Limits.Edges W A.T a d from ⟨ha,hl,hb,hn,h₁,h₂⟩)
  refine ⟨H,⟨hh,hsa,ha,hs,hl,hb,hv,hr⟩,fun K hK => ?_⟩
  exact (W.space.vectors.generator h A).unique hK.1 hh

theorem upper_constant (h : Conditions W R) (C : Reconstruction.Components W R rank)
    (hg : Submodule.span ℂ (J : Set L) = ⊤) (hn : Normalized W R T J)
    (hm : 0 < m) (e : Particle W m p) (z : Pairs W m T)
    (r : ℝ) (hb : ∀ D : ℝ, 0 < D → ScalarThreshold W.W shiftTest T D →
      r*D ∈ energyTests (fun l => W.coefficient l l)) : r ≤ 1/2 := by
  have he := e.exact_edges hm h C hg hn z
  have hu : r*(2*m) ∈ Limits.cuts W :=
    hb _ (mul_pos two_pos hm) ((he.spin _ (mul_pos two_pos hm)).mpr le_rfl)
  rw [he.energy,mem_Iic] at hu
  nlinarith

theorem best_constant (h : Conditions W R) (C : Reconstruction.Components W R rank)
    (hg : Submodule.span ℂ (J : Set L) = ⊤) (hn : Normalized W R T J)
    (hm : 0 < m) (e : Particle W m p) (z : Pairs W m T) :
    IsGreatest {r : ℝ | ∀ D : ℝ, 0 < D → ScalarThreshold W.W shiftTest T D →
      r*D ∈ energyTests (fun l => W.coefficient l l)} (1/2) := by
  refine ⟨?_,fun r => upper_constant h C hg hn hm e z r⟩
  intro b hb ht
  have he := e.exact_edges hm h C hg hn z
  change 1/2*b ∈ Limits.cuts W
  rw [he.energy,mem_Iic]
  linarith [(he.spin b hb).mp ht]

end SpinGap.Pilot.Shell
