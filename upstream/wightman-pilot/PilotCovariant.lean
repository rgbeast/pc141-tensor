module

public import PilotKernel
public import TensorWightman.Tests

@[expose] public section

/-! Covariance on Fourier tests follows from covariance of smeared
vacuum vectors and unitarity. Sector and mass-zero assumptions play
no role in this step. -/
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

structure Vectors (s : Spectral E) (I : Type) where
  D : I → Test →L[ℂ] E
  cov : ∀ i, Intertwines s.A (D i)

namespace Vectors

variable (V : Vectors s I)
def kernel : Pair.Kernel I := fun i j =>
  W (finite s.P.cyclic.some s.coefficients s.positive (V.cov i) (V.cov j))

lemma kernel_pair (i j : I) (f g : Test) (k : RawTest 1)
    (he : ∀ p ∈ cone, k (down p) = conj (f p) * g p) :
    V.kernel i j k = ⟪V.D i f,V.D j g⟫_ℂ :=
  pair _ s.coefficients s.positive (V.cov i) (V.cov j) f g k he

theorem carrier (i j : I) : Carriers.OnCompact (causal 1) (V.kernel i j) :=
  support _ s.positive

end Vectors

lemma test_ext {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] (M N : SchwartzMap Y ℂ →L[ℂ] ℂ)
    (h : ∀ f : SchwartzMap Y ℂ, HasCompactSupport ⇑f → M f = N f) (f : SchwartzMap Y ℂ) :
    M f = N f := by
  have hw : Carriers.OnCompact ∅ (M-N) := fun g hg _ => sub_eq_zero.mpr (h g hg)
  have he := germ_eq hw isClosed_empty (f := f) (g := 0) (fun _ hx => False.elim hx)
  rw [map_zero,sub_apply] at he
  exact sub_eq_zero.mp he

lemma factor (f : RawTest 1) (hf : HasCompactSupport ⇑f) :
    ∃ u v : Test, ∀ p, f (down p) = conj (u p) * v p := by
  obtain ⟨r,hr⟩ := hf.isBounded.exists_norm_le
  obtain ⟨u,hu⟩ := Growth.exists_cut (Y := Four) r
  refine ⟨u,onMom f,fun p => ?_⟩
  rw [onMom_apply]
  by_cases h : f (down p) = 0
  · simp [h]
  have h' := hr _ (subset_closure h)
  rw [down_norm] at h'
  rw [hu _ h',map_one,one_mul]

export TensorWightman.QFT.Corr (down_lift reframe reframe_apply)

lemma real_action (d : Axis) (a : ℝ) (i : Index r) :
    Fields.adj (Fields.realBoost d a (basis i)) = Fields.realBoost d a (basis i) := by
  unfold Fields.adj Fields.realBoost Fields.act
  congr 1
  funext k l
  have hb (j : Fin 4) : conj ((basis i).2 k j) = (basis i).2 k j := by
    change conj (if j = i.2 k then 1 else 0) = _
    split <;> simp_all [basis]
  have he (j : Fin 4) : conj (Pol.E d j) = Pol.E d j := by fin_cases j <;> simp [Pol.E]
  have he' (j : Fin 4) : conj (Pol.E0 j) = Pol.E0 j := by fin_cases j <;> simp [Pol.E0]
  simp only [Pol.adj,Pol.realLor,Pol.changePlane,Pol.proj,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,map_add,map_mul,map_sub,Complex.conj_ofReal,hb,he,he']

namespace Vectors
variable (V : Vectors s (Index r))

def pol (u : Args r) (f : Test) :=
  ∑ a : Fin (r u.1) → Fin 4, Fields.weight u a • V.D ⟨u.1,a⟩ f

lemma product (i j : Args r) (f g : Test) (k : RawTest 1)
    (he : ∀ p ∈ cone, k (down p) = conj (f p) * g p) :
    Fields.polar V.kernel (Fields.adj i) j k = ⟪V.pol i f,V.pol j g⟫_ℂ := by
  rw [Fields.polar_apply,pol,pol,sum_inner]
  apply Finset.sum_congr rfl
  intro a _
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [inner_smul_left,inner_smul_right,V.kernel_pair _ _ f g k he,mul_assoc]
  simp [Fields.weight,Fields.adj,Fields.act,Pol.adj,map_prod]
  exact Or.inl rfl

/-- Real Lorentz transformations of single smeared field vectors.
For b = -d.param a, reframe evaluates the test at B(b) p. -/
def Boosts : Prop := ∀ d a i f,
  Action.V s.A (-d.param a) (V.D i (reframe d a f)) =
    V.pol (Fields.realBoost d a (basis i)) f

theorem covariance (h : V.Boosts) (d : Axis) (a : ℝ) (i j : Index r) (f : RawTest 1) :
    V.kernel i j (pull (d.lift 1 a) f) =
      Fields.polar V.kernel (Fields.realBoost d a (basis i))
        (Fields.realBoost d a (basis j)) f := by
  let i' := Fields.realBoost d a (basis i)
  let j' := Fields.realBoost d a (basis j)
  let R := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (F := ℂ) (d.lift 1 a)
  apply test_ext ((V.kernel i j).comp R) (Fields.polar V.kernel i' j') _ f
  intro k hk
  obtain ⟨u,v,he⟩ := factor k hk
  have hh : ∀ p ∈ cone, R k (down p) =
      conj (reframe d a u p) * reframe d a v p := by
    intro p _
    change k (d.lift 1 a (down p)) = _
    rw [down_lift,he,reframe_apply,reframe_apply]
  rw [ContinuousLinearMap.comp_apply,V.kernel_pair _ _ _ _ _ hh]
  have hi : Fields.adj i' = i' := real_action d a i
  have hr := V.product i' j' u v k (fun p _ => he p)
  rw [hi] at hr
  rw [hr,← s.A.inner (s.A.pureBoost (-d.param a))]
  exact congrArg₂ (fun x y : E => ⟪x,y⟫_ℂ) (h d a i u) (h d a j v)

/-- W3 is still required. This form is the distributional identity
in the real relative spacetime coordinate. -/
def Local : Prop := ∀ i j (φ : SchwartzMap H4 ℂ),
  (∀ v ∈ tsupport φ, Tensor.Spacelike v) →
  V.kernel i j (Tensor.transform false φ) = V.kernel j i (Tensor.transform true φ)

theorem inputs (h : V.Boosts) (l : V.Local) : Fields.Inputs V.kernel :=
  ⟨V.carrier,V.covariance h,l⟩

end Vectors
end SpinGap.Pilot.Corr
