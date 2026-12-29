module

public import LimitsVacuum

@[expose] public section

/-! A necessary and sufficient scalar criterion for the limiting
Wightman hypotheses under pointwise convergence and stationary diagonals. -/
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

def ForwardLimit (X : ℕ → Functionals L) (G : Set L) (N : ℕ) (g : SpaceTest) :=
  ∀ p, Cluster.Sample G (samples N) p →
    Tendsto (fun n => reading g ((X n).coefficient p p)) atTop (𝓝 0)

structure Tests (X : ℕ → Functionals L) (A : L →ₛₗ[starRingEnd ℂ] L)
    (R : Labels L) (G : Set L) (U : Set H4) (N : ℕ) (g : SpaceTest) : Prop where
  adjoint : ∀ b i, R.onLabel b (A i) = A (R.onLabel b i)
  invariant : InvariantAtLimit X R
  locality : LocalAtLimit X
  forward : ForwardLimit X G N g
  vacuum : TightVacuum X G U N

namespace Approaches
variable (h : Approaches X A w)

theorem invariant (hr : h.limit.Covariant R) : InvariantAtLimit X R := by
  intro b p
  have ht := (h.words (R.act b p)).sub (h.words p)
  have he : w (R.act b p) - w p = 0 := sub_eq_zero.mpr (hr.invariant b p)
  rwa [he] at ht

theorem commute (hl : h.limit.Local) : LocalAtLimit X := by
  intro i j f g hf hg hs l r
  have ht := (h.words (l ++ (i,f)::(j,g)::r)).sub (h.words (l ++ (j,g)::(i,f)::r))
  have he : w (l ++ (i,f)::(j,g)::r) - w (l ++ (j,g)::(i,f)::r) = 0 :=
    sub_eq_zero.mpr (hl i j f g hf hg hs l r)
  rwa [he] at ht

variable (hs : ∀ n, Stationary (X n)) (hg : Submodule.span ℂ G = ⊤)
    (N : ℕ) (hf : Mask futureSetᶜ f)
include hs hg hf

theorem forward_iff (hc : h.limit.Covariant R) :
    ForwardLimit X G N f ↔ ∀ p, SpectralZero (h.limit.coefficient p p) futureSetᶜ := by
  rw [← (samples_determine N).diagonal hg hc hf.open_set]
  constructor
  · intro h₁ p hp
    exact (word_zero hc hf p).mp (tendsto_nhds_unique (h.diagonal_read hs p f) (h₁ p hp))
  · intro h₁ p hp
    have ht := h.diagonal_read hs p f
    rwa [(word_zero hc hf p).mpr (h₁ p hp)] at ht

theorem tests_iff (hu : IsOpen U) (hne : U.Nonempty) :
    Tests X A R G U N f ↔ Conditions h.limit R := by
  constructor
  · intro t
    have hc := h.covariant_of t.adjoint t.invariant
    have hb : Basic h.limit R :=
      ⟨hc,h.local_of t.locality,(h.forward_iff hs hg N hf hc).mp t.forward⟩
    exact (h.simple_iff hs hb hu hne hg N).mp t.vacuum
  · intro c
    exact ⟨c.covariant.adjoint,h.invariant c.covariant,h.commute c.locality,
      (h.forward_iff hs hg N hf c.covariant).mpr c.forward,
      (h.simple_iff hs ⟨c.covariant,c.locality,c.forward⟩ hu hne hg N).mpr c⟩

end Approaches

end SpinGap.Pilot.Limits
