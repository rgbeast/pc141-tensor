module

public import ReehCriterion

@[expose] public section

/-! Local cyclicity on an original field Hilbert space. The
one-smear norm test agrees with the original operator normalization. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Reeh
open Profile Last Last.Bochner
open Reconstruction
open Corr (SpaceTest)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {W : Functionals L}
    {M : Motion E} {V : Cyclic W.kernel E}
open Cluster
variable {U : Set H4} {u : E} {l r : Words L} {G : Set L} {N : ℕ}
open Wightman
variable {I : Type} [Fintype I] {p : I → Words L} {c : I → ℂ}
open Flux (Ix)
variable {R : Labels L} {f g : SpaceTest} {T : Ix → Ix → L} {B : L}
open ChargeBoundary Wightman.FieldsOn
variable {a : ℝ} {q : Window} {φ ψ τ : SpaceTest} {x : H4} {D : ℝ}
variable {J : Finset L} {Tag : Type} {rank : Tag → ℕ}
variable {d : Last.Data E} {F : FieldsOn d L} (C : F.Components rank)

open Original

include C in
theorem original_cyclic (hu : IsOpen U) (hne : U.Nonempty) :
    Total (fun p : {p : Words L // Localized U p} => (F.polynomial p.1 : E)) :=
  (as_spectrum (original C)).reeh_schlieder hu hne

include C in
theorem original_total (hu : IsOpen U) (hne : U.Nonempty)
    (hg : Submodule.span ℂ G = ⊤) (N : ℕ) :
    Total (fun p : selected G U N => (F.polynomial p.1 : E)) :=
  (as_spectrum (original C)).sampled_total hu hne hg N

variable (h : Compatible F R) (A : F.CompactStress)

include h in
theorem original_charge (ha : 0 < a) (hq : Window.Fits a q) (hf : WaveTest (NearZero a) f) (B : L) :
    ChargeCheck (functionals C) (A.T 0 0) B q.test f ↔ A.Commutator B :=
  (charge_iff (h.conditions C) (h.stress C A) ha hq hf B).trans scalar_charge_iff

include h in
theorem original_residual (ha : 0 < a) (hq : Window.Fits a q) (hf : WaveTest (NearZero a) f) :
    residual (functionals C) A.T J q.test f = 0 ↔ ∀ B ∈ J, A.Commutator B := by
  let S := of_tensor (h.stress C A) (original C) hf
  rw [residual_zero]
  exact ⟨fun hh B hb => (original_charge C h A ha hq hf B).mp (hh.2.2 B hb),
    fun h₁ => ⟨S.symmetric,S.conserved,
      fun B hb => (original_charge C h A ha hq hf B).mpr (h₁ B hb)⟩⟩

end SpinGap.Pilot.Reeh
