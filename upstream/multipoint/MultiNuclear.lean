module

public import MultiCriterion
public import Mathlib.Analysis.LocallyConvex.Barrelled

@[expose] public section

/-! A Schwartz kernel on a pair of arbitrary finite words, extended by the Baire theorem. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Multi
open Profile Tube
open Schwartz (S)
open Tests (tensor tensorRight tensorLeft)
open Modulation (Test)
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] {n m : ℕ}

/-- The weak continuity test for a bilinear form may be made on
a dense set in its second variable. -/
lemma first_of_dense (A : S X →ₗ[ℂ] S Y →L[ℂ] B)
    (hd : Dense {y | Continuous (fun x => A x y)}) (y : S Y) :
    Continuous (fun x => A x y) := by
  let : BaireSpace (S X) := Schwartz.baire
  obtain ⟨u,hu,hy⟩ := mem_closure_iff_seq_limit.mp (hd y)
  let T (k : ℕ) : S X →L[ℂ] B := {
    toFun := fun g => A g (u k)
    map_add' := by intro g v; simp
    map_smul' := by intro c g; simp
    cont := hu k }
  have h : Tendsto (fun k g => T k g) atTop (𝓝 (fun g => A g y)) :=
    tendsto_pi_nhds.mpr fun g => ((A g).continuous.tendsto y).comp hy
  exact (continuousLinearMapOfTendsto T h).continuous

variable [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]

def uncons (n : ℕ) (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] : (Points (n+1) × Y) ≃L[ℝ] Four × (Points n × Y) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun p => (p.1 0,Fin.tail p.1,p.2)
    invFun := fun p => (Fin.cons p.1 p.2.1,p.2.2)
    left_inv := by intro p; simp
    right_inv := by intro p; simp
    map_add' := by intro p q; rfl
    map_smul' := by intro c p; rfl }

lemma first_tensor (A : S X →ₗ[ℂ] S (Points n × Y) →L[ℂ] B)
    (h : ∀ f g, Continuous (fun x => A x (tensor f g))) :
    ∀ y, Continuous (fun x => A x y) := by
  apply first_of_dense
  refine Tests.tensor_dense.mono ?_
  intro y hy
  change Continuous (fun x => A x y)
  refine SpinGap.span_induction (R := ℂ) (p := fun z => Continuous (fun x => A x z)) hy ?_ ?_ ?_ ?_
  · rintro _ ⟨f,g,rfl⟩
    exact h f g
  · simp only [map_zero]
    exact continuous_const
  · intro u v hu hv
    simp only [map_add]
    exact hu.add hv
  · intro c v hv
    simp only [_root_.map_smul]
    exact continuous_const.smul hv

def restrict_head (P : Tests.Pairing (Points (n+1)) Y B) (f : Test) :
    Tests.Pairing (Points n) Y B where
  A := P.A.comp ((Lists.pack n).comp (tensorRight f)).toLinearMap
  first := fun g => (P.first g).comp ((Lists.pack n).comp (tensorRight f)).continuous

def lift_head (P : Tests.Pairing (Points (n+1)) Y B)
    (D : Test → S (Points n × Y) →L[ℂ] B)
    (h : ∀ f g h, D f (tensor g h) = (restrict_head P f).A g h) :
    Tests.Pairing Four (Points n × Y) B := by
  have he (f : Test) (g : RawTest n) (k : S Y) :
      D f (tensor g k) = P.A (Lists.pack n (tensor f g)) k := h f g k
  let A : Test →ₗ[ℂ] S (Points n × Y) →L[ℂ] B := {
    toFun := D
    map_add' := by
      intro x y
      apply Tests.tensor_ext
      intro g k
      simp only [add_apply,he]
      change P.A (Lists.pack n (tensorLeft g (x+y))) k =
        P.A (Lists.pack n (tensorLeft g x)) k + P.A (Lists.pack n (tensorLeft g y)) k
      simp
    map_smul' := by
      intro c x
      apply Tests.tensor_ext
      intro g k
      simp only [smul_apply,he,RingHom.id_apply]
      change P.A (Lists.pack n (tensorLeft g (c • x))) k = c • P.A (Lists.pack n (tensorLeft g x)) k
      simp }
  refine ⟨A,first_tensor A (fun g k => ?_)⟩
  change Continuous (fun x => D x (tensor g k))
  simp_rw [he]
  exact (P.first k).comp ((Lists.pack n).comp (tensorLeft g)).continuous

variable [CompleteSpace B] [NormedSpace ℝ B]

theorem finite_kernel (P : Tests.Pairing (Points n) Y B) :
    ∃ D : S (Points n × Y) →L[ℂ] B, ∀ f g, D (tensor f g) = P.A f g := by
  induction n with
  | zero =>
    refine ⟨(P.A Lists.one).comp (Tests.atSlice 0),fun f g => ?_⟩
    have he : Tests.atSlice 0 (tensor f g) = f 0 • g := SchwartzMap.ext fun _ => rfl
    rw [ContinuousLinearMap.comp_apply,he,_root_.map_smul]
    conv_rhs => rw [Lists.empty_eval f (fun _ => 0),_root_.map_smul]
    rfl
  | succ n ih =>
    choose D h using fun f => ih (restrict_head P f)
    let Q := lift_head P D h
    let U := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (F := ℂ) (uncons n Y).symm
    let K := (Q.jointMap coords).comp U
    refine ⟨K,fun f g => ?_⟩
    let J : RawTest (n+1) →L[ℂ] B := {
      toFun := fun f => P.A f g
      map_add' := by intro x y; simp
      map_smul' := by intro c x; simp
      cont := P.first g }
    have he : K.comp (tensorLeft g) = J := by
      apply Lists.ext
      intro u
      let t := Lists.simple (Fin.tail u)
      have he' : U (tensor (Lists.simple u) g) = tensor (u 0) (tensor t g) := by
        apply SchwartzMap.ext
        rintro ⟨p,q,y⟩
        change Lists.simple u (Fin.cons p q) * g y = u 0 p * (t q * g y)
        rw [Lists.simple]
        change (u 0 ((Fin.cons p q : Points (n+1)) 0) * t (Fin.tail (Fin.cons p q : Points (n+1)))) * g y = _
        rw [Fin.cons_zero,Fin.tail_cons,mul_assoc]
      change Q.jointMap coords (U (tensor (Lists.simple u) g)) = _
      rw [he',Tests.Pairing.jointMap_tensor]
      exact h _ _ _
    exact congrArg (fun T : RawTest (n+1) →L[ℂ] B => T f) he

end SpinGap.Pilot.Multi
