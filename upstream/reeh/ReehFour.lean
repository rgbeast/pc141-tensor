module

public import ReehSlide

@[expose] public section

/-! Equivalence between real-time translation normalization and one
vacuum norm check per generating label. The two test functions are
prescribed independently of the theory. -/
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
variable (h : Conditions W R) (A : TensorData W R)
    (ha : 0 < a) (hq : Window.Fits a q)
include h ha hq

lemma fixed_window (B : L) :
    LocalVacuumLaw W.W (A.T 0 0) B q.test ↔ ScalarCharge W.W (A.T 0 0) B := by
  let Y := W.space.vectors
  have hh : tsupport q.α ⊆ Ioo (-(9*a)) (9*a) :=
    hq.1.trans (Ioo_subset_Ioo (by linarith) (by linarith))
  have he := (prescribed_vacuum_iff (A := Y.stress h A) (B := B)
    (show 0 < 9*a by positivity) q.regular q.bounded hq.2 q.smooth q.compact hh q.unit).trans
    (scalar_charge_iff (A := Y.stress h A) (B := B)).symm
  rw [Y.vacuum_words] at he
  exact he

theorem fixed_action (B : L) (hc : ScalarCharge W.W (A.T 0 0) B)
    (hg : Inside (NearZero a) g) : defect W.space.vectors (A.T 0 0) B q.test g = 0 := by
  obtain ⟨Y,hY,hh⟩ := (fixed_window h A ha hq B).mpr hc
  obtain ⟨f,hf⟩ := wave_test (inter_mem hY (near_mem ha))
  have hm : WaveTest (NearZero a) f := { hf with
    inside := ⟨hf.inside.1,hf.inside.2.trans inter_subset_right⟩ }
  let V := W.space.vectors
  have he := hh f hf.inside.1 hf.real (hf.inside.2.trans inter_subset_left)
  have hk : ChargeCheck W (A.T 0 0) B q.test f :=
    (charge_test (system V h) q.test_support hf.inside.1).mpr he
  exact one_local (system V h) hm _ (slides V h A B ha hq) ((check_iff V).mp hk) hg

theorem charge_iff (hf : WaveTest (NearZero a) f) (B : L) :
    ChargeCheck W (A.T 0 0) B q.test f ↔ ScalarCharge W.W (A.T 0 0) B := by
  let V := W.space.vectors
  rw [check_iff V]
  refine ⟨fun hz => ?_,fun hc => fixed_action h A ha hq B hc hf.inside⟩
  apply (fixed_window h A ha hq B).mp
  refine ⟨NearZero a,near_mem ha,fun g hc _ hg => ?_⟩
  apply (charge_test (system V h) q.test_support hc).mp
  apply (check_iff V).mpr
  exact one_local (system V h) hf _ (slides V h A B ha hq) hz ⟨hc,hg⟩

theorem operator_charge_iff (hf : WaveTest (NearZero a) f) (B : L) :
    ChargeCheck W (A.T 0 0) B q.test f ↔ (W.space.vectors.stress h A).Commutator B := by
  rw [charge_iff h A ha hq hf,← scalar_charge_iff,W.space.vectors.vacuum_words]
  rfl

end SpinGap.Pilot.Reeh
