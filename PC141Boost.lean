module

public import PC141Words

@[expose] public section

/-!
# The stress component as one species in the multiplet

Rank two suffices to deduce the boost rule of the PC-141 stress field.
Hermiticity and the spanning condition are automatic. Symmetry and
conservation remain independent conditions on the vacuum distributions.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
open TensorWightman TensorWightman.QFT
open TensorWightman.QFT.Reconstruction
open TensorWightman.QFT.ComponentData
open TensorWightman.QFT.TensorLabels (component vector)

namespace PC141.Tensor

variable {Tag : Type} {r : Tag → ℕ} {D : Kernels r} {n : ℕ}
open Fields (Index unitVec)

def pair (h : n = 2) (i j : Fin 4) : Fin n → Fin 4 :=
  fun l => ![i,j] (Fin.cast h l)

lemma pair_sum {L : Type} [AddCommMonoid L] (h : n = 2) (f : (Fin n → Fin 4) → L) :
    ∑ x, f x = ∑ k : Fin 4, ∑ l : Fin 4, f (pair h k l) := by
  subst n
  rw [← SpinGap.Pilot.Null.bij.sum_comp f,Fintype.sum_prod_type]
  rfl

lemma pair_product (h : n = 2) (a : Last.Proper) (i j k l : Fin 4) :
    (∏ m, vector a (unitVec (pair h i j m)) (pair h k l m)) =
    vector a (unitVec i) k * vector a (unitVec j) l := by
  subst n
  rw [Fin.prod_univ_two]
  rfl

def index {t : Tag} (ht : r t = 2) (i j : Fin 4) : Index r := ⟨t,pair ht i j⟩

def stress {t : Tag} (ht : r t = 2) (i j : Fin 4) : Space r :=
  component (index ht i j)

lemma axis_eq (i : Fin 4) : TensorLabels.unit i = SpinGap.Pilot.Null.U i :=
  SpinGap.Pilot.Null.unit_eq i

lemma boost_entry (b : Space3) (i k : Fin 4) :
    vector (Frame.boostAt b).lin (unitVec i) k =
      (SpinGap.Pilot.Null.entry (SpinGap.Pilot.boost b (SpinGap.Pilot.Null.U i)) k : ℂ) := by
  rw [SpinGap.Pilot.Null.vector_entry,
    show Last.out (Frame.boostAt b).lin.val.val = B b from Frame.linear_boost b]
  rfl

variable {t : Tag} (ht : r t = 2)

theorem boost (b : Space3) (i j : Fin 4) :
    (action r).onLabel (SpinGap.Pilot.Reconstruction.Frame.boostAt b) (stress ht i j) =
      ∑ k, ∑ l, (↑(SpinGap.Pilot.Null.entry (SpinGap.Pilot.boost b (SpinGap.Pilot.Null.U i)) k *
        SpinGap.Pilot.Null.entry (SpinGap.Pilot.boost b (SpinGap.Pilot.Null.U j)) l) : ℂ) •
        stress ht k l := by
  let a := (Frame.boostAt b).lin
  change TensorLabels.transform r a (component (index ht i j)) = _
  rw [TensorLabels.transform_component,Wightman.contract]
  change (∑ x : Fin (r t) → Fin 4,
    (∏ m, vector a (unitVec (pair ht i j m)) (x m)) • component (r := r) ⟨t,x⟩) = _
  rw [pair_sum ht]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  dsimp only [a]
  rw [pair_product,boost_entry,boost_entry,Complex.ofReal_mul]
  rfl

theorem real (h : WightmanAxioms D) (i j : Fin 4) :
    (theory h).A (stress ht i j) = stress ht i j :=
  TensorLabels.hermitian _

end PC141.Tensor
