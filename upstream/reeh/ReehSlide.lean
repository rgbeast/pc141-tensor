module

public import ReehCharge
public import ReehWindow

@[expose] public section

/-! Stress conservation and locality leave the commutator unchanged
as the normalized time function and spatial plateau are moved. This gives
local translation covariance of the defect for a fixed current test. -/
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
variable (V) (h : Conditions W R) (A : TensorData W R)

lemma commutes_defect (hc : commutes (V.stress h A) B (φ-τ) ψ) :
    defect V (A.T 0 0) B φ ψ = defect V (A.T 0 0) B τ ψ := by
  have he : V.field (A.T 0 0) (φ-τ) (V.field B ψ (V.element [])) =
      V.field B ψ (V.field (A.T 0 0) (φ-τ) (V.element [])) := hc (V.element [])
  simp only [map_sub,LinearMap.sub_apply,V.act] at he
  have hh := congrArg Subtype.val he
  simp only [Submodule.coe_sub,V.value] at hh
  rw [defect_apply,defect_apply]
  congr 2
  exact sub_eq_sub_iff_sub_eq_sub.mp hh

include h in
lemma replace (B : L) {q' : Window} (hq : Window.Allows a q)
    (hq' : Window.Allows a q') (hc : HasCompactSupport ⇑ψ)
    (hs : tsupport ψ ⊆ NearZero ((8*a-2*a)/3)) :
    defect V (A.T 0 0) B q.test ψ = defect V (A.T 0 0) B q'.test ψ := by
  have ht := (V.stress h A).time_independent B q.smooth q.compact q'.smooth q'.compact
    hq.1 hq'.1 (q.unit.trans q'.unit.symm) q.regular q.bounded hq.2 hc hs
  have he := (V.stress h A).space_independent B q'.smooth q'.compact hq'.1
    q.regular q.bounded hq.2 q'.regular q'.bounded hq'.2 hc hs
  exact (commutes_defect V h A ht).trans (commutes_defect V h A he)

theorem system (V : Cyclic W.kernel E) (h : Conditions W R) :
    WordSystem (V.motion h.covariant) V :=
  ⟨V.translate h.covariant,h.locality,h.forward⟩

theorem slides (B : L) (ha : 0 < a) (hq : Window.Fits a q) :
    Slides (V.motion h.covariant) (NearZero a) (defect V (A.T 0 0) B q.test) := by
  intro ψ hψ x hx
  have he := replace V h A B (hq.allows ha) (hq.moved hx)
    (shift_compact _ hψ.1) (shifted_near hψ hx)
  rw [Window.moved_test,defect_shift (system V h)] at he
  exact he

end SpinGap.Pilot.Reeh
