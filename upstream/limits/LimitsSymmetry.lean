module

public import LimitsPositive

@[expose] public section

/-! Covariance and locality at the limit, including asymptotic versions
where only the difference of each fixed pair of matrix entries tends to zero. -/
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

def InvariantAtLimit (X : ℕ → Functionals L) (R : Labels L) :=
  ∀ b p, Tendsto (fun n => (X n).W (R.act b p) - (X n).W p) atTop (𝓝 0)

def LocalAtLimit (X : ℕ → Functionals L) :=
  ∀ (i j : L) (f g : SpaceTest), HasCompactSupport ⇑f → HasCompactSupport ⇑g →
    Separate f g → ∀ l r : Words L, Tendsto (fun n =>
      (X n).W (l ++ (i,f) :: (j,g) :: r) - (X n).W (l ++ (j,g) :: (i,f) :: r))
      atTop (𝓝 0)

namespace Approaches
variable (h : Approaches X A w)
include h

theorem equality (hz : Tendsto (fun n => (X n).W p - (X n).W q) atTop (𝓝 0)) :
    w p = w q := sub_eq_zero.mp (tendsto_nhds_unique ((h.words p).sub (h.words q)) hz)

theorem covariant_of (ha : ∀ b i, R.onLabel b (A i) = A (R.onLabel b i))
    (hr : InvariantAtLimit X R) : h.limit.Covariant R :=
  ⟨ha,fun b p => h.equality (hr b p)⟩

theorem local_of (hl : LocalAtLimit X) : h.limit.Local :=
  fun i j f g hf hg hs l r => h.equality (hl i j f g hf hg hs l r)

theorem covariant (hr : ∀ n, (X n).Covariant R) : h.limit.Covariant R := by
  apply h.covariant_of
  · rw [← h.adjoint 0]
    exact (hr 0).adjoint
  · intro b p
    simp only [fun n => (hr n).invariant b p,sub_self]
    exact tendsto_const_nhds

theorem locality (hl : ∀ n, (X n).Local) : h.limit.Local := by
  apply h.local_of
  intro i j f g hf hg hs l r
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
    (sub_eq_zero.mpr (hl n i j f g hf hg hs l r)).symm)

end Approaches

end SpinGap.Pilot.Limits
