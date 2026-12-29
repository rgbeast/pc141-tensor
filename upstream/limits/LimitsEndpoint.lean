module

public import LimitsFrequent

@[expose] public section

/-! Reduction to strict interior cuts. Compact support of the Fourier
test absorbs the last step to the endpoint, including a possible boundary atom. -/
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

variable {c : H4 → ℂ} {b d : ℝ}

lemma below (hb : 0 < b) (hbd : b ≤ d) (h : SpectralZero c (spinWindow d)) :
    SpectralZero c (spinWindow b) := by
  intro f hf hu
  apply h f hf
  intro p hp
  exact ⟨(hu hp).1,(hu hp).2.trans_le (pow_le_pow_left₀ hb.le hbd 2)⟩

lemma low_eq (m : ℝ) : neighborhood m \ {0} = lowMass m := by
  ext x
  change (Last.square x < m^2 ∧ x ≠ 0) ↔ (x ≠ 0 ∧ Last.square x < m^2)
  exact and_comm

lemma window_approximation (hD : 0 < D) (hf : HasCompactSupport ⇑f)
    (ht : tsupport f ⊆ spinWindow D) :
    ∃ b : ℝ, 0 < b ∧ b < D ∧ tsupport f ⊆ spinWindow b := by
  by_cases hn : (tsupport f).Nonempty
  · obtain ⟨p,hp,hmax⟩ := hf.exists_isMaxOn hn square_continuous.continuousOn
    obtain ⟨b,hb,hb'⟩ := exists_between ((Real.sqrt_lt' hD).mpr (ht hp).2)
    have hb₀ := (Real.sqrt_nonneg _).trans_lt hb
    refine ⟨b,hb₀,hb',fun q hq => ⟨(ht hq).1,?_⟩⟩
    exact (hmax hq).trans_lt ((Real.sqrt_lt' hb₀).mp hb)
  · exact ⟨D/2,half_pos hD,half_lt_self hD,fun p hp => (hn ⟨p,hp⟩).elim⟩

theorem endpoint (hD : 0 < D)
    (hs : ∀ b : ℝ, 0 < b → b < D → SpectralZero c (spinWindow b)) :
    SpectralZero c (spinWindow D) := by
  intro f hf ht
  obtain ⟨b,hb,hb',hb''⟩ := window_approximation hD hf ht
  exact hs b hb hb' f hf hb''

def Certified (W : Functionals L) (R : Labels L) (T : Ix → Ix → L)
    (J : Finset L) (D : ℝ) :=
  Conditions W R ∧ Normalized W R T J ∧ ScalarThreshold W.W shiftTest T D

theorem Certified.lower (h : Certified W R T J d) (hb : 0 < b) (hbd : b ≤ d) :
    Certified W R T J b :=
  ⟨h.1,h.2.1,below hb hbd h.2.2⟩

theorem certified_iff (K : Kinematics A R rank) (ha : W.A = A) (P : Probes D) :
    Certified W R K.T J D ↔ Conditions W R ∧ score W K.T J P = 0 :=
  ⟨fun h => ⟨h.1,(finite_criterion P h.1 (K.current ha)).mpr h.2⟩,
   fun h => ⟨h.1,(finite_criterion P h.1 (K.current ha)).mp h.2⟩⟩

end SpinGap.Pilot.Limits
