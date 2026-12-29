module

public import LimitsConnected

@[expose] public section

/-! Removing exactly the vacuum line before checking a window
containing zero detects additional translation-invariant vectors. -/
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

variable (s : WordSystem M V)
include s

omit [CompleteSpace E] in
lemma connected_pair (p : Words L) : connected W p =
    pair M (V.vacuum.Q (V.ket p)) (V.vacuum.Q (V.ket p)) := by
  funext x
  have he (u : E) : ⟪V.vacuum.Ω,M.shift x u⟫_ℂ = ⟪V.vacuum.Ω,u⟫_ℂ := by
    rw [← neg_neg x,← M.move_shift,s.fixes]
  have hc := Vacuum.State.commute V.vacuum (M.shift x) (s.fixes x)
    (fun v => by rw [s.fixes,he]) (V.ket p)
  rw [connected,← s.coefficient,pair,pair,hc,
    Vacuum.State.q_symmetric V.vacuum,Vacuum.State.q_idempotent V.vacuum,
    TensorWightman.Vacuum.State.Q,sub_apply,one_apply_eq_self,inner_sub_right,
    V.vacuum.project,inner_smul_right,he,V.vacuum_value,← inner_conj_symm _ V.vacuum.Ω,
    V.vacuum_value,mul_comm]

theorem connected_measure (hs : IsOpen S) (p : Words L) :
    SpectralZero (connected W p) S ↔
    (s.regular (V.vacuum.Q (V.ket p))).lawMeasure S = 0 := by
  rw [connected_pair s]
  exact (s.regular _).spectral_zero_iff hs

theorem vacuum_projection (hs : IsOpen S) (h₀ : (0:H4) ∈ S)
    (hz : SpectralZero (connected W p) S) :
    s.P (V.ket p) = V.vacuum.P (V.ket p) := by
  let v := V.vacuum.Q (V.ket p)
  have hm : (s.regular v).lawMeasure {0} = 0 :=
    measure_mono_null (singleton_subset_iff.mpr h₀) ((connected_measure s hs p).mp hz)
  have ht : s.P v = 0 := by
    rw [s.applied,← norm_eq_zero,← sq_eq_zero_iff,(s.regular v).bochner.cut_norm,hm,
      ENNReal.toReal_zero]
  change s.P (V.ket p - V.vacuum.P (V.ket p)) = 0 at ht
  rw [map_sub,V.vacuum.project,_root_.map_smul,s.fixes_vacuum] at ht
  exact sub_eq_zero.mp ht

theorem connected_simple (hs : IsOpen S) (h₀ : (0:H4) ∈ S)
    (hz : ∀ p : Words L, Cluster.Compact p → SpectralZero (connected W p) S) :
    WordSystem.Simple M V := by
  apply s.diagonal_iff.mpr
  intro p hp
  rw [vacuum_projection s hs h₀ (hz _ hp),V.vacuum.project,inner_smul_left,V.vacuum_value]

end SpinGap.Pilot.Limits
