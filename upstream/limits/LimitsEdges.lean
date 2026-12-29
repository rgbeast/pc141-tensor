module

public import LimitsTransfer

@[expose] public section

/-! One-sided stability of both edges. A nonzero limiting correlator
prevents loss of spectral weight on every sufficiently late approximation. -/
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

def cuts (W : Functionals L) := energyTests (fun p => W.coefficient p p)

structure Edges (W : Functionals L) (T : Ix → Ix → L) (m Δ : ℝ) : Prop where
  energy : cuts W = Iic m
  least : IsLeast (probeSupport W.W shiftTest T) Δ
  spin : ∀ b : ℝ, 0 < b → (ScalarThreshold W.W shiftTest T b ↔ b ≤ Δ)
  nonneg : 0 ≤ m
  lower : m ≤ Δ
  upper : Δ ≤ 2*m

theorem edges_of (c : Conditions W R) (C : Reconstruction.Components W R rank)
    (hg : Submodule.span ℂ (J : Set L) = ⊤) (ht : Normalized W R T J)
    (he : W.Excited) : ∃ m Δ, Edges W T m Δ := by
  obtain ⟨K,hk,hc⟩ := ht
  rw [← hk] at hc ⊢
  obtain ⟨m,Δ,hm,hΔ,hb,h₀,h₁,h₂,_⟩ := Functionals.inequality_two c C K hg hc he
  exact ⟨m,Δ,hm,hΔ,hb,h₀,h₁,h₂⟩

lemma upper_limit {d : ℕ → ℝ} {D : ℝ} (hd : ∀ n, 0 ≤ d n)
    (hb : ∀ b : ℝ, D < b → ∀ᶠ n in atTop, d n < b) :
    limsup d atTop ≤ D := by
  have hu : IsBoundedUnder (· ≤ ·) atTop d :=
    ⟨D+1,(hb _ (lt_add_one _)).mono fun _ h => h.le⟩
  exact (limsup_le_iff (isCoboundedUnder_le_of_le atTop hd) hu).mpr hb

namespace Approaches
variable (h : Approaches X A w) (hs : ∀ n, Stationary (X n))
    {m d : ℕ → ℝ} {M₀ Δ : ℝ}
include hs

theorem energy_upper (he : cuts h.limit = Iic M₀)
    (hm : ∀ n, cuts (X n) = Iic (m n)) {b : ℝ} (hb : M₀ < b) :
    ∀ᶠ n in atTop, m n < b := by
  by_contra hn
  have hz : b ∈ cuts h.limit := by
    intro p
    apply h.diagonal_often hs
    apply (not_eventually.mp hn).mono
    intro n hi
    have hc : b ∈ cuts (X n) := by rw [hm]; exact not_lt.mp hi
    exact hc p
  rw [he] at hz
  exact not_le.mpr hb hz

variable (K : Kinematics A R rank) (hg : Submodule.span ℂ (J : Set L) = ⊤)
include hg

theorem spin_upper (he : Edges h.limit K.T M₀ Δ)
    (hd : ∀ n, Certified (X n) R K.T J (d n)) {b : ℝ} (hb : Δ < b) :
    ∀ᶠ n in atTop, d n < b := by
  by_contra hn
  have hp := (he.nonneg.trans he.lower).trans_lt hb
  have ht := h.frequent hs K hg hp ((not_eventually.mp hn).mono
    fun n hi => (hd n).lower hp (not_lt.mp hi))
  exact not_le.mpr hb ((he.spin b hp).mp ht.2.2)

theorem semicontinuity (he : Edges h.limit K.T M₀ Δ)
    (hc : ∀ n, Conditions (X n) R ∧ Normalized (X n) R K.T J)
    (hn : ∀ n, Edges (X n) K.T (m n) (d n)) :
    limsup m atTop ≤ M₀ ∧ limsup d atTop ≤ Δ := by
  refine ⟨upper_limit (fun n => (hn n).nonneg)
    (fun _ => h.energy_upper hs he.energy (fun n => (hn n).energy)),
    upper_limit (fun n => (hn n).nonneg.trans (hn n).lower) ?_⟩
  intro b hb
  by_contra h'
  have hp := (he.nonneg.trans he.lower).trans_lt hb
  have ht := h.frequent hs K hg hp ((not_eventually.mp h').mono fun n hi =>
    ⟨(hc n).1,(hc n).2,((hn n).spin b hp).mpr (not_lt.mp hi)⟩)
  exact not_le.mpr hb ((he.spin b hp).mp ht.2.2)

end Approaches

end SpinGap.Pilot.Limits
