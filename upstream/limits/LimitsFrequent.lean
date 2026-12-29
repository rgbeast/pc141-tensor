module

public import LimitsGap

@[expose] public section

/-! An exclusion valid at arbitrarily late indices survives in the
limit. No particular subsequence need be fixed in advance. -/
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

theorem spectral_frequent {c : ℕ → H4 → ℂ} {d : H4 → ℂ}
    (hc : ∀ n, Continuous (c n)) (hb : ∃ C : ℝ, ∀ n x, ‖c n x‖ ≤ C)
    (hd : ∀ x, Tendsto (fun n => c n x) atTop (𝓝 (d x)))
    (hs : ∃ᶠ n in atTop, SpectralZero (c n) S) : SpectralZero d S := by
  intro f hf hu
  exact tendsto_nhds_unique_of_frequently_eq
    (integral_limit hc hb hd (Bochner.transform f) scale_continuous)
    tendsto_const_nhds (hs.mono fun _ he => he f hf hu)

namespace Approaches
variable (h : Approaches X A w)

include h in
theorem equal_often (he : ∃ᶠ n in atTop, (X n).W p = (X n).W q) : w p = w q :=
  tendsto_nhds_unique_of_frequently_eq (h.words p) (h.words q) he

variable (hs : ∀ n, Stationary (X n))
include hs

theorem diagonal_often (p : Words L)
    (he : ∃ᶠ n in atTop, SpectralZero ((X n).coefficient p p) S) :
    SpectralZero (h.limit.coefficient p p) S :=
  spectral_frequent (fun n => (X n).continuous_coefficient p p)
    (h.uniform hs p) (h.coefficient p p) he

theorem connected_often (p : Words L)
    (he : ∃ᶠ n in atTop, SpectralZero (connected (X n) p) S) :
    SpectralZero (connected h.limit p) S :=
  spectral_frequent (fun n => connected_cont (X n) p)
    (h.connected_bound hs p) (h.connected_limit p) he

theorem basic (hb : ∃ᶠ n in atTop, Basic (X n) R) : Basic h.limit R := by
  constructor
  · constructor
    · obtain ⟨n,hn⟩ := hb.exists
      change ∀ g i, R.onLabel g (A i) = A (R.onLabel g i)
      rw [← h.adjoint n]
      exact hn.covariant.adjoint
    · intro g p
      exact h.equal_often (hb.mono fun _ h' => h'.covariant.invariant g p)
  · intro i j f g hf hg ht l r
    exact h.equal_often (hb.mono fun _ h' => h'.locality i j f g hf hg ht l r)
  · exact fun p => h.diagonal_often hs p (hb.mono fun _ h' => h'.forward p)

theorem isolated (ho : IsOpen S) (h₀ : (0:H4) ∈ S)
    (he : ∃ᶠ n in atTop, Conditions (X n) R ∧
      ∀ p, SpectralZero ((X n).coefficient p p) (S \ {0})) :
    Conditions h.limit R ∧ ∀ p, SpectralZero (h.limit.coefficient p p) (S \ {0}) := by
  have b := h.basic hs (R := R)
    (he.mono fun _ hn => ⟨hn.1.covariant,hn.1.locality,hn.1.forward⟩)
  have hc (p : Words L) : SpectralZero (connected h.limit p) S := by
    apply h.connected_often hs
    apply he.mono
    intro n hn
    let t := Reeh.system (X n).space.vectors hn.1
    exact subtract t ho (t.some_iff.mpr hn.1.cluster) hn.2 p
  obtain ⟨ho',hz⟩ := (connected_iff b.system ho h₀).mp hc
  exact ⟨⟨b.covariant,b.locality,b.forward,b.system.some_iff.mp ho'⟩,hz⟩

end Approaches

end SpinGap.Pilot.Limits
