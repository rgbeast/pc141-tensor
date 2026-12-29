module

public import LimitsLabels

@[expose] public section

/-! All tests of the approximation scheme refer to finite-stage scalar
data. They characterize exactly the limit assumptions used in Stage I. -/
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

structure Scheme (X : ℕ → Functionals L) (A : L →ₛₗ[starRingEnd ℂ] L)
    (K : Kinematics A R rank) (J : Finset L) (U : Set H4) (N : ℕ)
    (f : SpaceTest) (P : Probes D) : Prop where
  general : Tests X A R (J : Set L) U N f
  vanishing : Tendsto (fun n => score (X n) K.T J P) atTop (𝓝 0)

theorem Approaches.scheme_iff (h : Approaches X A w)
    (hs : ∀ n, Stationary (X n)) (K : Kinematics A R rank)
    (hu : IsOpen U) (hne : U.Nonempty) (hg : Submodule.span ℂ (J : Set L) = ⊤)
    (N : ℕ) (hf : Mask futureSetᶜ f) (P : Probes D) :
    Scheme X A K J U N f P ↔
    Conditions h.limit R ∧ Normalized h.limit R K.T J ∧
      ScalarThreshold w shiftTest K.T D := by
  have he := h.tests_iff hs hg N hf hu hne (R := R)
  have h₁ (c : Conditions h.limit R) : score h.limit K.T J P = 0 ↔
      Normalized h.limit R K.T J ∧ ScalarThreshold w shiftTest K.T D :=
    finite_criterion P c (K.current (show h.limit.A = A from rfl))
  constructor
  · intro t
    have c := he.mp t.general
    exact ⟨c,(h₁ c).mp (h.scores_iff.mp t.vanishing)⟩
  · rintro ⟨c,hz⟩
    exact ⟨he.mpr c,h.scores_iff.mpr ((h₁ c).mpr hz)⟩

namespace Scheme
variable {K : Kinematics A R rank}
    (s : Scheme X A K J U N f P) (h : Approaches X A w)
    (hs : ∀ n, Stationary (X n)) (hu : IsOpen U) (hne : U.Nonempty)
    (hg : Submodule.span ℂ (J : Set L) = ⊤) (hf : Mask futureSetᶜ f)
include s h hs hu hne hg hf

theorem conditions : Conditions h.limit R :=
  (h.tests_iff hs hg N hf hu hne).mp s.general

theorem threshold : ScalarThreshold w shiftTest K.T D :=
  ((h.scheme_iff hs K hu hne hg N hf P).mp s).2.2

theorem normalization : Normalized h.limit R K.T J :=
  ((h.scheme_iff hs K hu hne hg N hf P).mp s).2.1

theorem cluster {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {z : ι → H4}
    (hz : Escapes l z) :
    ∀ p q, Tendsto (fun i => w (dagger A p ++ shiftWord (z i) q))
      l (𝓝 (conj (w p) * w q)) := by
  have c := s.conditions h hs hu hne hg hf
  let t := (Basic.mk c.covariant c.locality c.forward).system
  exact t.all_sequences (t.some_iff.mpr c.cluster) hz

end Scheme

end SpinGap.Pilot.Limits
