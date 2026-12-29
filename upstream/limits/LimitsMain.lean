module

public import LimitsUpper

@[expose] public section

/-! A limsup version of the scalar gap theorem. Divergence of the
admissible cuts forces exact factorization of all limiting moments. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Limits
open Profile Last Last.Bochner
open Reconstruction Wightman
open Corr (SpaceTest)
variable {L : Type} [AddCommGroup L] [Module ℂ L]
    {R : Labels L} {W : Functionals L} {X : ℕ → Functionals L}
    {A : L →ₛₗ[starRingEnd ℂ] L} {w : Words L → ℂ}
open Criterion Cluster
variable {S : Set H4} {f g : SpaceTest} {p q : Words L}
open Reeh Wightman.FieldsOn
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {V : Cyclic W.kernel E} {D : ℝ} {G : Set L} {U : Set H4} {N : ℕ}
open Diagonal Reconstruction.Functionals
open Flux (Ix)
variable {Tag : Type} {rank : Tag → ℕ} {J : Finset L} {T : Ix → Ix → L}
    {P : Probes D}

theorem no_variance (he : ¬ W.Excited) (l r : Words L) : W.W (l ++ r) = W.W l * W.W r := by
  let Y := W.space.vectors
  have he' : Y.vacuum.Q (Y.ket r) = 0 :=
    (Y.projection_iff r).mpr (by_contra fun h => he ⟨r,h⟩)
  have hr : Y.ket r = W.W r • Y.vacuum.Ω := by
    change Y.ket r - Y.vacuum.P (Y.ket r) = 0 at he'
    rw [Y.vacuum.project,Y.vacuum_value] at he'
    exact sub_eq_zero.mp he'
  have hl : ⟪Y.ket (dagger W.A l),Y.vacuum.Ω⟫_ℂ = W.W l := by
    change ⟪Y.ket (dagger W.A l),Y.ket []⟫_ℂ = _
    rw [Y.gram,TensorWightman.QFT.Reconstruction.Functionals.kernel,dagger_twice,List.append_nil]
  calc
    _ = ⟪Y.ket (dagger W.A l),Y.ket r⟫_ℂ := by
      rw [Y.gram,TensorWightman.QFT.Reconstruction.Functionals.kernel,dagger_twice]
    _ = _ := by rw [hr,inner_smul_right,hl,mul_comm]

namespace Approaches
variable (h : Approaches X A w) (K : Kinematics A R rank)
    (hg : Submodule.span ℂ (J : Set L) = ⊤)
    {d : ℕ → ℝ} (hc : ∀ n, Certified (X n) R K.T J (d n))
include h hg hc

theorem limsup_gap (hd : ∀ n, 0 ≤ d n) (hD : 0 < D) (hb : D ≤ limsup d atTop)
    (p q : Words L) :
    SpectralZero (fun x => w (dagger A p ++ shiftWord x q)) (lowMass (D/2)) ∧
    SpectralZero (fun x => w (dagger A p ++ shiftWord x q)) (energyWindow (D/2)) :=
  (h.positive_limsup K hg hc hd hD hb).gap (K.components rfl) hg hD p q

theorem limsup_operator (hd : ∀ n, 0 ≤ d n) (hD : 0 < D) (hb : D ≤ limsup d atTop) :
    ∃ c : Conditions h.limit R,
    (physical c).J.projection (lowMass (D/2)) = 0 ∧
    (physical c).J.projection (energyWindow (D/2)) = 0 ∧
    (∃! H : h.limit.Hilbert →ₗ.[ℂ] h.limit.Hilbert, Generates (physical c) H ∧ IsSelfAdjoint H ∧
      (∀ z ∈ reducedSpectrum H (physical c).o, z.im = 0 ∧ D/2 ≤ z.re)) ∧
    (∀ u : h.limit.Hilbert, ⟪(physical c).o.Ω,u⟫_ℂ = 0 → ∀ t : ℝ, 0 ≤ t →
      ‖System.heatOp (physical c) t u‖ ≤ Real.exp (-(D/2*t)) * ‖u‖) :=
  let he := h.positive_limsup K hg hc hd hD hb
  ⟨he.1,he.operator_gap (K.components rfl) hg hD⟩

theorem factorizes (hd : ∀ b : ℝ, ∃ᶠ n in atTop, b < d n) (p q : Words L) :
    w (p ++ q) = w p * w q := no_variance (h.unbounded K hg hc hd) p q

theorem bounded_above (he : ∃ p q, w (p ++ q) ≠ w p * w q) :
    ∃ b : ℝ, ∀ᶠ n in atTop, d n ≤ b := by
  by_contra hn
  obtain ⟨p,q,hne⟩ := he
  apply hne
  apply h.factorizes K hg hc
  intro b
  exact (not_eventually.mp (fun h' => hn ⟨b,h'⟩)).mono (fun _ t => not_le.mp t)

end Approaches

end SpinGap.Pilot.Limits
