module

public import PilotCommutator
public import TensorWightman.Tests

@[expose] public section

/-! Translation and real boost laws for the physical test transform.
The Jacobian follows from the Lorentz determinant. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Corr
open Profile
open Modulation (Test)
open Tensor (P1 only)
open Tube (RawTest)
open Fields (Index Args basis weight)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {I Tag : Type} {r : Tag → ℕ} {s : Spectral E}
open Tensor (transform Spacelike)

export TensorWightman.QFT.Corr
  (character_add transform_translate eventB eventB_apply eventB_det eventB_map character_boost
   transform_boost)

/-- Hermitian bosonic components on an invariant domain. Only the
vacuum instances of W2 and W3 will be needed. The test pullback is
expressed by evaluation on the forward image of a point. -/
structure Operators (s : Spectral E) (I : Type) where
  domain : Submodule ℂ E
  vacuum : s.o.Ω ∈ domain
  field : I → SpaceTest →ₗ[ℂ] domain →ₗ[ℂ] domain
  continuous : ∀ i (v : domain), Continuous (fun f => (field i f v : E))
  hermitian : ∀ i f (u v : domain),
    ⟪(field i f u : E),(v : E)⟫_ℂ = ⟪(u : E),(field i (adj f) v : E)⟫_ℂ
  commute : ∀ i j f g, Separated f g →
    ∀ v : domain, field i f (field j g v) = field j g (field i f v)
  translations : ∀ q i f, ∃ g : SpaceTest,
    (∀ x, g (x + coords q) = f x) ∧
    s.A.T q (field i f ⟨s.o.Ω,vacuum⟩ : E) = (field i g ⟨s.o.Ω,vacuum⟩ : E)

namespace Operators

variable (O : Operators s I)
def Ω : O.domain := ⟨s.o.Ω,O.vacuum⟩

def fieldVec (i : I) : SpaceTest →L[ℂ] E where
  toFun f := (O.field i f O.Ω : E)
  map_add' f g := by rw [map_add]; rfl
  map_smul' c f := by rw [_root_.map_smul]; rfl
  cont := O.continuous i O.Ω

def momentum (i : I) : Test →L[ℂ] E := (O.fieldVec i).comp fromMom

lemma momentum_cov (i : I) : Intertwines s.A (O.momentum i) := by
  intro q f k he
  obtain ⟨g,hg,hv⟩ := O.translations q i (fromMom f)
  have hk : k = forward g := by
    apply SchwartzMap.ext
    intro p
    rw [he,transform_translate q hg,left]
  rw [hk,momentum,ContinuousLinearMap.comp_apply,right]
  exact hv.symm

def vectors : Vectors s I := ⟨O.momentum,O.momentum_cov⟩

lemma field_value (i : I) (φ : SpaceTest) :
    O.vectors.value i φ = (O.field i φ O.Ω : E) := by
  change O.fieldVec i (fromMom (forward φ)) = _
  rw [right]
  rfl

theorem comm : O.vectors.SpacelikeComm := by
  intro i j f g h
  rw [field_value,field_value,field_value,field_value,O.hermitian,O.hermitian,
    adj_involutive,adj_involutive,O.commute i j f g h]

variable (C : Operators s (Index r))

/-- The actual real-space tensor covariance on the vacuum. No spectral
multipliers or correlators appear. -/
def Tensorial : Prop := ∀ (d : Axis) (a : ℝ) (i : Index r) (f : SpaceTest), ∃ g : SpaceTest,
  (∀ x, g (eventB (-d.param a) x) = f x) ∧
  Action.V s.A (-d.param a) (C.field i f C.Ω : E) =
    ∑ u : Fin (r i.1) → Fin 4,
      Fields.weight (Fields.realBoost d a (Fields.basis i)) u • (C.field ⟨i.1,u⟩ g C.Ω : E)

theorem boosts (h : C.Tensorial) : C.vectors.Boosts := by
  intro d a i f
  let k := reframe d a f
  obtain ⟨g,hg,hv⟩ := h d a i (fromMom k)
  have he : forward g = f := by
    ext p
    rw [transform_boost _ hg,left]
    change reframe d a f _ = _
    rw [reframe_apply,neg_neg]
    exact congrArg f ((frame (d.param a)).left p)
  have ht : g = fromMom f := by rw [← he,right]
  rw [ht] at hv
  exact hv

/-- Both the support and the real exchange relation have been proved.
The continuation theorem now applies without hypotheses on a W kernel. -/
theorem inputs (h : C.Tensorial) : Fields.Inputs C.vectors.kernel :=
  C.vectors.build (C.boosts h) C.comm

end Operators
end SpinGap.Pilot.Corr
