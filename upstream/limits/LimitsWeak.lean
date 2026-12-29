module

public import LimitsAverage

@[expose] public section

/-! No extra vacuum weight in a sequence. The integer scale may
depend on the word and the tolerance, and is fixed before taking the limit. -/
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

def avg (W : Functionals L) (p : Words L) (r : ℝ) :=
  (average (connected W p) r).re

def NoAtom (X : ℕ → Functionals L) (p : Words L) :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, avg (X n) p k < ε

theorem Approaches.avg_limit (h : Approaches X A w) (hs : ∀ n, Stationary (X n))
    (p : Words L) (r : ℝ) :
    Tendsto (fun n => avg (X n) p r) atTop (𝓝 (avg h.limit p r)) := by
  have hc : Continuous (fun x : H4 => scale (r • x)) :=
    scale_continuous.comp (show Continuous (fun x : H4 => r • x) by fun_prop)
  have h₁ := integral_limit (fun n => connected_cont (X n) p)
    (h.connected_bound hs p) (h.connected_limit p) (Bochner.transform (D.complex plate)) hc
  exact (Complex.continuous_re.tendsto _).comp h₁

lemma small_iff {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {b : ℝ}
    (hc : ∀ r, Tendsto (fun n => F n r) atTop (𝓝 (f r)))
    (hb : 0 ≤ b) (hl : ∀ r, 0 < r → b ≤ f r)
    (ht : Tendsto f atTop (𝓝 b)) :
    (∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, F n k < ε) ↔ b = 0 := by
  constructor
  · intro hz
    by_contra hn
    have hp := lt_of_le_of_ne hb (Ne.symm hn)
    obtain ⟨k,hk,he⟩ := hz _ (half_pos hp)
    have h₁ := le_of_tendsto (hc k) (he.mono fun _ h => h.le)
    exact (not_le.mpr (half_lt_self hp)) ((hl k (by exact_mod_cast hk)).trans h₁)
  · intro hb' ε he
    rw [hb'] at ht
    obtain ⟨k,hk,hf⟩ := ((eventually_gt_atTop (0:ℕ)).and
      ((ht.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds he))).exists
    exact ⟨k,hk,(hc k).eventually (gt_mem_nhds hf)⟩

theorem atom_iff (s : WordSystem M V) (p : Words L)
    (hc : ∀ r, Tendsto (fun n => avg (X n) p r) atTop (𝓝 (avg W p r))) :
    NoAtom X p ↔ s.P (V.vacuum.Q (V.ket p)) = 0 := by
  let v := V.vacuum.Q (V.ket p)
  have he : avg W p = fun r => (average (pair M v v) r).re := by
    funext r
    rw [avg,connected_pair s]
  have hl (r : ℝ) (hr : 0 < r) : ‖s.P v‖^2 ≤ avg W p r := by
    rw [he,s.applied]
    exact atom_bound (s.regular v) hr
  have ht : Tendsto (avg W p) atTop (𝓝 (‖s.P v‖^2)) := by
    rw [he,s.applied]
    exact limit_average (s.regular v)
  exact (small_iff hc (sq_nonneg _) hl ht).trans (sq_eq_zero_iff.trans norm_eq_zero)

end SpinGap.Pilot.Limits
