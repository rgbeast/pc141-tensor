module

public import LimitsWeak

@[expose] public section

/-! Vacuum simplicity of the limiting functional can be checked on
words in any fixed nonempty open region, without a prescribed positive radius. -/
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

def TightVacuum (X : ℕ → Functionals L) (G : Set L) (U : Set H4) (N : ℕ) :=
  ∀ p ∈ selected G U N, NoAtom X p

theorem no_atom_test (s : WordSystem M V) (p : Words L)
    (hc : ∀ r, Tendsto (fun n => avg (X n) p r) atTop (𝓝 (avg W p r))) :
    NoAtom X p ↔ Cluster.Test W p := by
  rw [atom_iff s p hc,s.test_iff]
  change s.P (V.ket p - V.vacuum.P (V.ket p)) = 0 ↔ _
  have he : s.P (V.vacuum.P (V.ket p)) = V.vacuum.P (V.ket p) := by
    rw [V.vacuum.project,_root_.map_smul,s.fixes_vacuum]
  rw [map_sub,he,sub_eq_zero]
  constructor
  · intro ha
    rw [ha,V.vacuum.project,inner_smul_left,V.vacuum_value]
  · intro ha
    apply s.only_if
    rw [← inner_conj_symm _ V.vacuum.Ω,V.vacuum_value]
    exact ha

theorem no_atom_simple (s : WordSystem M V)
    (hc : ∀ p r, Tendsto (fun n => avg (X n) p r) atTop (𝓝 (avg W p r)))
    (hu : IsOpen U) (hne : U.Nonempty) (hg : Submodule.span ℂ G = ⊤) (N : ℕ) :
    TightVacuum X G U N ↔ WordSystem.Simple M V := by
  rw [Reeh.simple_iff s hu hne hg N]
  exact forall_congr' fun p => forall_congr' fun _ => no_atom_test s p (hc p)

namespace Approaches
variable (h : Approaches X A w)

theorem simple_iff (hs : ∀ n, Stationary (X n)) (hb : Basic h.limit R)
    (hu : IsOpen U) (hne : U.Nonempty) (hg : Submodule.span ℂ G = ⊤) (N : ℕ) :
    TightVacuum X G U N ↔ Conditions h.limit R := by
  rw [no_atom_simple hb.system (h.avg_limit hs) hu hne hg N]
  exact ⟨fun he => ⟨hb.covariant,hb.locality,hb.forward,hb.system.some_iff.mp he⟩,
    fun hc => hb.system.some_iff.mpr hc.cluster⟩

end Approaches

end SpinGap.Pilot.Limits
