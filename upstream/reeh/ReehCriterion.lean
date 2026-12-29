module

public import ReehResidual

@[expose] public section

/-! The residual vanishes precisely for a symmetric conserved stress
tensor with the real-time translation normalization. The same test pair
can be chosen for every theory. -/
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
theorem test_pair (ha : 0 < a) :
    ∃ q : Window, ∃ f : SpaceTest, Window.Fits a q ∧ WaveTest (NearZero a) f := by
  obtain ⟨q,hq⟩ := Window.exists_window ha
  obtain ⟨f,hf⟩ := wave_test (near_mem ha)
  exact ⟨q,f,hq,hf⟩

namespace Current
variable (h : Conditions W R) (A : Current W R)
    (ha : 0 < a) (hq : Window.Fits a q) (hf : WaveTest (NearZero a) f)
    (hz : residual W A.T J q.test f = 0)

def stress (h : Conditions W R) (A : Current W R) (hf : WaveTest (NearZero a) f)
    (hz : residual W A.T J q.test f = 0) : TensorData W R :=
  let ht := residual_zero.mp hz
  let S : StressChecks W R f := ⟨A.T,A.real,A.boostLaw,ht.1,ht.2.1⟩
  S.tensor (system W.space.vectors h) hf

lemma label : (A.stress h hf hz).T = A.T := rfl

include ha hq in
theorem charges : ∀ B ∈ J, ScalarCharge W.W ((A.stress h hf hz).T 0 0) B :=
  fun B hb => (charge_iff h _ ha hq hf B).mp ((residual_zero.mp hz).2.2 B hb)

include h ha hq hf in
theorem exact_criterion :
    residual W A.T J q.test f = 0 ↔ Normalized W R A.T J := by
  constructor
  · intro hz
    exact ⟨A.stress h hf hz,rfl,A.charges h ha hq hf hz⟩
  · rintro ⟨K,ht,hc⟩
    rw [← ht] at hc ⊢
    let S := of_tensor K (system W.space.vectors h) hf
    exact residual_zero.mpr ⟨S.symmetric,S.conserved,
      fun B hb => (charge_iff h K ha hq hf B).mpr (hc B hb)⟩

include h ha hq hf in
theorem independent {a' : ℝ} {q' : Window} {f' : SpaceTest} (ha' : 0 < a')
    (hq' : Window.Fits a' q') (hf' : WaveTest (NearZero a') f') :
    residual W A.T J q.test f = 0 ↔ residual W A.T J q'.test f' = 0 :=
  (A.exact_criterion h ha hq hf).trans (A.exact_criterion h ha' hq' hf').symm

include ha hq in
theorem ward (C : Reconstruction.Components W R rank)
    (hg : Submodule.span ℂ (J : Set L) = ⊤) :
    (W.space.vectors.components h C).family.EquationOne
      (W.space.vectors.stress h (A.stress h hf hz)).tensor (-1) :=
  Functionals.ward h C _ hg (A.charges h ha hq hf hz)

end Current

end SpinGap.Pilot.Reeh
