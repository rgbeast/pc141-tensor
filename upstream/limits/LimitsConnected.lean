module

public import LimitsRead

@[expose] public section

/-! Connected diagonal coefficients have a scalar limit even before
the vacuum projection of the limiting theory is identified. -/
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

def connected (W : Functionals L) (p : Words L) (x : H4) :=
  W.coefficient p p x - conj (W.W p) * W.W p

lemma connected_cont (W : Functionals L) (p : Words L) :
    Continuous (connected W p) :=
  (W.continuous_coefficient p p).sub continuous_const

namespace Approaches
variable (h : Approaches X A w)

theorem subtraction (p : Words L) :
    Tendsto (fun n => conj ((X n).W p) * (X n).W p) atTop
      (𝓝 (conj (h.limit.W p) * h.limit.W p)) :=
  ((Complex.continuous_conj.tendsto _).comp (h.words p)).mul (h.words p)

theorem connected_limit (p : Words L) (x : H4) :
    Tendsto (fun n => connected (X n) p x) atTop (𝓝 (connected h.limit p x)) :=
  (h.coefficient p p x).sub (h.subtraction p)

variable (hs : ∀ n, Stationary (X n))
include hs

include h in
theorem connected_bound (p : Words L) : ∃ C : ℝ, ∀ n x, ‖connected (X n) p x‖ ≤ C := by
  obtain ⟨B,hB⟩ := h.uniform hs p
  obtain ⟨C,hC⟩ := (h.subtraction p).norm.bddAbove_range
  exact ⟨B+C,fun n x => (norm_sub_le _ _).trans (add_le_add (hB n x) (hC (mem_range_self n)))⟩

theorem connected_read (p : Words L) (g : SpaceTest) :
    Tendsto (fun n => reading g (connected (X n) p)) atTop
      (𝓝 (reading g (connected h.limit p))) :=
  reading_limit (fun n => connected_cont (X n) p) (h.connected_bound hs p) (h.connected_limit p) g

theorem connected_zero (p : Words L)
    (he : ∀ᶠ n in atTop, SpectralZero (connected (X n) p) S) :
    SpectralZero (connected h.limit p) S :=
  spectral_limit (fun n => connected_cont (X n) p)
    (h.connected_bound hs p) (h.connected_limit p) he

end Approaches

end SpinGap.Pilot.Limits
