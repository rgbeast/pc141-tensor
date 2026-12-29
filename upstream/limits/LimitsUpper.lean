module

public import LimitsEdges

@[expose] public section

/-! Closure at a strictly positive upper limit of admissible cuts.
The limit may lose all excitations, so nontriviality is stated separately. -/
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

variable {d m : ℕ → ℝ}

theorem Certified.operator_gap (h : Certified W R T J D) (C : Reconstruction.Components W R rank)
    (hg : Submodule.span ℂ (J : Set L) = ⊤) (hD : 0 < D) :
    (physical h.1).J.projection (lowMass (D/2)) = 0 ∧
    (physical h.1).J.projection (energyWindow (D/2)) = 0 ∧
    (∃! H : W.Hilbert →ₗ.[ℂ] W.Hilbert, Generates (physical h.1) H ∧ IsSelfAdjoint H ∧
      (∀ z ∈ reducedSpectrum H (physical h.1).o, z.im = 0 ∧ D/2 ≤ z.re)) ∧
    (∀ u : W.Hilbert, ⟪(physical h.1).o.Ω,u⟫_ℂ = 0 → ∀ t : ℝ, 0 ≤ t →
      ‖System.heatOp (physical h.1) t u‖ ≤ Real.exp (-(D/2*t)) * ‖u‖) := by
  obtain ⟨K,he,hc⟩ := h.2.1
  have ht := h.2.2
  rw [← he] at ht hc
  exact Functionals.operator_gap h.1 C K hg hc hD ht

namespace Approaches
variable (h : Approaches X A w) (K : Kinematics A R rank)
    (hg : Submodule.span ℂ (J : Set L) = ⊤)
include hg

theorem positive_limsup (hc : ∀ n, Certified (X n) R K.T J (d n))
    (hd : ∀ n, 0 ≤ d n) (hD : 0 < D) (hb : D ≤ limsup d atTop) :
    Certified h.limit R K.T J D :=
  h.variable_threshold (fun n => stationary (hc n).1.covariant) K hg hD hc
    (fun _ hl => frequently_lt_of_lt_limsup
      (isCoboundedUnder_le_of_le atTop hd) (hl.trans_le hb))

theorem inherited_edges (hc : ∀ n, Conditions (X n) R ∧ Normalized (X n) R K.T J)
    (hn : ∀ n, Edges (X n) K.T (m n) (d n))
    (he : h.limit.Excited) (hD : 0 < limsup d atTop) :
    Conditions h.limit R ∧ Normalized h.limit R K.T J ∧
    ∃ M₀ Δ : ℝ, Edges h.limit K.T M₀ Δ ∧ limsup m atTop ≤ M₀ ∧
      limsup d atTop ≤ Δ ∧ limsup d atTop / 2 ≤ M₀ := by
  have hs (n : ℕ) := stationary (hc n).1.covariant
  have b := h.transfer hs K hg hD (fun b hb hl =>
    (frequently_lt_of_lt_limsup
      (isCoboundedUnder_le_of_le atTop (fun n => (hn n).nonneg.trans (hn n).lower)) hl).mono
      fun n hi => ⟨(hc n).1,(hc n).2,((hn n).spin b hb).mpr hi.le⟩)
  obtain ⟨M₀,Δ,e⟩ := edges_of b.1 (K.components rfl) hg b.2.1 he
  obtain ⟨hm,hd⟩ := h.semicontinuity hs K hg e hc hn
  exact ⟨b.1,b.2.1,M₀,Δ,e,hm,hd,by linarith [e.upper]⟩

theorem unbounded (hc : ∀ n, Certified (X n) R K.T J (d n))
    (hd : ∀ b : ℝ, ∃ᶠ n in atTop, b < d n) : ¬h.limit.Excited := by
  have hs (n : ℕ) := stationary (hc n).1.covariant
  have b := h.variable_threshold hs K hg zero_lt_one hc (fun a _ => hd a)
  intro he
  obtain ⟨M₀,Δ,e⟩ := edges_of b.1 (K.components rfl) hg b.2.1 he
  obtain ⟨n,hn,hn'⟩ := ((hd (Δ+1)).and_eventually
    (h.spin_upper hs K hg e hc (lt_add_one _))).exists
  exact (not_lt.mpr hn.le) hn'

end Approaches

end SpinGap.Pilot.Limits
