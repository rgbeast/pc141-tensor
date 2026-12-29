module

public import PilotSpacetime
public import TensorWightman.Fields

@[expose] public section

/-! A time-last Wightman field system. These are the operator axioms
used below, written in Lean 4.12. The label space is arbitrary. The
stress tensor and its normalization are supplementary physical data. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Wightman
open Profile
open Last (pos mom Data)
open Corr (SpaceTest)
open Flux (Ix)
open Null (U entry)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {s : Spectral E} {d : Data E} {L : Type} [AddCommGroup L] [Module ℂ L]

open Stress (label)
open Fields (Index)
open Corr (Operators)

export TensorWightman.QFT.Wightman (word)

abbrev System (d : Data E) (L : Type) [AddCommGroup L] [Module ℂ L] :=
  TensorWightman.QFT.Wightman.System d L

namespace System
export TensorWightman.QFT.Wightman.System (mk)

open TensorWightman.QFT.Wightman.System (tests vec)
variable (W : System d L)

lemma transformed (g : d.M.G) (i : L) (f : SpaceTest) :
    d.M.onStates g (W.vec i f) = W.vec (W.onLabels g i) (W.onTests g f) := by
  have hv : (⟨d.M.onStates g W.Ω,W.invariant g W.Ω.2⟩ : W.domain) = W.Ω :=
    Subtype.ext (W.fixes g)
  unfold vec
  rw [W.covariance,hv]

end System

variable {W : System d L}

/-- Label tensors use indices (time,1,2,3); positions in tests still
use (1,2,3,time). Conservation is the distributional spacetime equation
on the original common domain, not a condition on matrix elements. -/
structure StressTensor (W : System d L) where
  T : Ix → Ix → L
  real : ∀ i j, W.adjointLabel (T i j) = T i j
  translation : ∀ x i j, W.onLabels (d.M.pureTranslation x) (T i j) = T i j
  boostLaw : ∀ b i j, W.onLabels (d.M.action.pureBoost b) (T i j) =
    ∑ k, ∑ l, (↑(entry (boost b (U i)) k * entry (boost b (U j)) l) : ℂ) • T k l
  symmetry : ∀ i j f v, W.field (T i j) f v = W.field (T j i) f v
  divergence : ∀ j f v,
    (∑ i, (Polarization.sign i : ℂ) • W.field (T i j) (partialLast i f) v) = 0

namespace StressTensor
open TensorWightman.QFT.Wightman.System (vec)
variable (A : StressTensor W)
def name (i : Index Stress.rank) := A.T (i.2 (0 : Fin 2)) (i.2 (1 : Fin 2))
lemma name_label (i j : Ix) : A.name (label i j) = A.T i j := rfl

def operators : Stress.System d.spectral where
  domain := W.domain
  vacuum := W.vacuum
  field := fun i => (W.field (A.name i)).comp adapt.toLinearMap
  continuous := fun i v => (W.tempered _ v).comp adapt.continuous
  hermitian := by
    intro i f u v
    change ⟪(W.field (A.name i) (adapt f) u : E),(v : E)⟫_ℂ =
      ⟪(u : E),(W.field (A.name i) (adapt (Corr.adj f)) v : E)⟫_ℂ
    rw [W.adjoint,adapt_adj,name,A.real]
  commute := fun i j _ _ h v => W.locality (A.name i) (A.name j) _ _ (separate h) v
  translations := by
    intro q i f
    let g := d.M.pureTranslation (pos q)
    refine ⟨original (W.onTests g (adapt f)),fun x => ?_,?_⟩
    · rw [original_apply,← translate_image d q x,W.tests,adapt_apply,ordered.apply_symm_apply]
    · change d.M.onStates g (W.vec (A.name i) (adapt f)) =
        W.vec (A.name i) (adapt (original (W.onTests g (adapt f))))
      erw [W.transformed,adapt_original]
      dsimp only [name,g]
      rw [A.translation]

lemma original_vec (i j : Ix) (f : SpaceTest) :
    A.operators.fieldVec (label i j) f = W.vec (A.T i j) (adapt f) := rfl

theorem symmetric : Stress.symmetric A.operators := by
  apply Wightman.symmetric
  intro i j f
  rw [original_vec,original_vec,vec,vec,A.symmetry i j]

theorem conserved : Stress.conserved A.operators := by
  apply Wightman.conserved
  intro j f
  simp only [original_vec,adapt_derivative,vec]
  have he := congrArg W.domain.subtype (A.divergence j (adapt f) W.Ω)
  simp only [map_sum,_root_.map_smul,map_zero] at he
  exact he

lemma unit (i : Ix) : Null.V (U i) = Fields.unitVec i := by
  rw [Null.V,← Null.unit_eq,TensorWightman.QFT.TensorLabels.real_unit]

lemma basis (i j : Ix) :
    Fields.basis (label i j) = Null.pair (U i) (U j) := by
  unfold Fields.basis Null.pair label
  rw [unit,unit]
  congr 1
  funext k
  change Fin 2 at k
  fin_cases k <;> rfl

lemma weight (a : Axis) (r : ℝ) (i j : Ix) (m : Null.Choices) :
    Fields.weight (Fields.realBoost a r (Fields.basis (label i j))) m =
      ↑(entry (boost (-a.param r) (U i)) (m 0) * entry (boost (-a.param r) (U j)) (m 1)) := by
  have he := Full.pair_real a (-r) (U i) (U j)
  have hneg : a.param (-r) = -a.param r := by simp [Axis.param]
  rw [neg_neg,hneg] at he
  rw [basis,he]
  exact Null.pair_weight _ _ _

lemma boost_vec (b : Space3) (i j : Ix) (f : SpaceTest) :
    W.vec (W.onLabels (d.M.action.pureBoost b) (A.T i j)) f =
    ∑ k, ∑ l, (↑(entry (boost b (U i)) k * entry (boost b (U j)) l) : ℂ) •
      W.vec (A.T k l) f := by
  rw [A.boostLaw]
  simp only [vec,map_sum,_root_.map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    Submodule.coe_sum,Submodule.coe_smul_of_tower]

lemma label_cases (i : Index Stress.rank) : ∃ a b, i = label a b := by
  obtain ⟨⟨⟩,m⟩ := i
  exact ⟨m (0 : Fin 2),m (1 : Fin 2),Null.label_eq m⟩

theorem tensorial : A.operators.Tensorial := by
  intro a r m f
  obtain ⟨i,j,rfl⟩ := label_cases m
  let g := d.M.action.pureBoost (-a.param r)
  let k := W.onTests g (adapt f)
  refine ⟨original k,fun x => ?_,?_⟩
  · rw [original_apply,← boost_image d _ x]
    dsimp only [k,g]
    erw [W.tests,adapt_apply,ordered.apply_symm_apply]
  · change d.M.onStates g (W.vec (A.T i j) (adapt f)) =
      ∑ u : Null.Choices, Fields.weight (Fields.realBoost a r (Fields.basis (label i j))) u •
      W.vec (A.T (u 0) (u 1)) (adapt (original k))
    erw [W.transformed,adapt_original,← Null.bij.sum_comp,Fintype.sum_prod_type]
    simp only [weight]
    exact A.boost_vec _ _ _ _

end StressTensor
end SpinGap.Pilot.Wightman
