module

public import MultiNuclear

@[expose] public section

/-! Isolate the common translation and the two lists of physical gap momenta. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Multi
open Profile Tube
open Lists (Cut)
open Tests (tensor tensorRight tensorLeft atSlice)
open Modulation (Test)
open Schwartz (S)
open TensorWightman.QFT.Wightman.System (sharp prepend)
variable {n m l : ℕ}

abbrev Sides (n m : ℕ) := Points n × Points m
abbrev Joint (n m : ℕ) := S (Sides n m)
abbrev Kernel (n m : ℕ) := Joint n m →L[ℂ] ℂ

def fullSum (n : ℕ) : Points n →L[ℝ] Four :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => ∑ i, p i
    map_add' := by intro p q; simp [Finset.sum_add_distrib]
    map_smul' := by intro a p; simp [Finset.smul_sum] }

def total (n : ℕ) := (fullSum n).comp (Lists.gaps n).symm.toContinuousLinearMap

lemma total_gaps (p : Points n) : total n (Lists.gaps n p) = ∑ i, p i := by
  change fullSum n ((Lists.gaps n).symm (Lists.gaps n p)) = _
  rw [(Lists.gaps n).symm_apply_apply]
  rfl

lemma total_zero (p : Points 0) : total 0 p = 0 := by rw [Subsingleton.elim p 0,map_zero]
lemma total_first (p : Points (n+1)) : total (n+1) p = p 0 := by
  obtain ⟨q,rfl⟩ := (Lists.gaps (n+1)).surjective p
  rw [total_gaps,← Lists.sums_zero]
  rfl

def transfer (n m : ℕ) : Sides n m →L[ℝ] Four :=
  (total n).comp (ContinuousLinearMap.fst ℝ _ _) -
    (total m).comp (ContinuousLinearMap.snd ℝ _ _)

def shear (n m : ℕ) : (Four × Sides n m) ≃L[ℝ] (Four × Sides n m) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun p => (p.1 - transfer n m p.2,p.2)
    invFun := fun p => (p.1 + transfer n m p.2,p.2)
    left_inv := by intro p; simp
    right_inv := by intro p; simp
    map_add' := by intro p q; simp; abel
    map_smul' := by intro c p; simp [smul_sub] }

def peelMiddle (n m : ℕ) :
    (Points n × Points (m+1)) ≃L[ℝ] Four × Sides n m :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun p => (p.2 0,Lists.gaps n p.1,Lists.gaps m (Fin.tail p.2))
    invFun := fun p => ((Lists.gaps n).symm p.2.1,
      Fin.cons p.1 ((Lists.gaps m).symm p.2.2))
    left_inv := by intro p; simp
    right_inv := by intro p; simp
    map_add' := by intro p q; simp [show Fin.tail (p.2+q.2) = Fin.tail p.2 + Fin.tail q.2 by rfl]
    map_smul' := by intro c p; simp [show Fin.tail (c • p.2) = c • Fin.tail p.2 by rfl] }

variable (D : Cut n (m+1) l)
def separateGaps : Points l ≃L[ℝ] Four × Sides n m :=
  (D.pair.trans (peelMiddle n m)).trans (shear n m)

lemma separateGaps_fst (p : Points l) :
    (separateGaps D p).1 = ∑ i, p i := by
  change (D.pair p).2 0 - (total n (Lists.gaps n (D.pair p).1) -
    total m (Lists.gaps m (Fin.tail (D.pair p).2))) = _
  rw [total_gaps,total_gaps,← D.sum_pieces,D.pair_eval,Fin.sum_univ_succ (D.pieces p).2]
  simp only [Pi.neg_apply,Finset.sum_neg_distrib,Fin.tail]
  abel

def insertCommon : Joint n m →L[ℂ] RawTest l :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (separateGaps D)).comp (tensorRight heat)

lemma insertCommon_apply (F : Joint n m) (p : Points l) :
    insertCommon D F p = heat (∑ i, p i) * F (Lists.gaps n (D.pair p).1,
      Lists.gaps m (Fin.tail (D.pair p).2)) := by
  rw [← separateGaps_fst D]
  rfl

def restrictTotal (n m : ℕ) : S (Four × Sides n m) →L[ℂ] Joint n m :=
  (atSlice 0).comp (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (shear n m).symm)

lemma restrictTotal_apply (F : S (Four × Sides n m)) (p : Sides n m) :
    restrictTotal n m F p = F (transfer n m p,p) := by
  change F (0 + transfer n m p,p) = _
  rw [zero_add]

lemma restrictTotal_onto (n m : ℕ) : Surjective (restrictTotal n m) := by
  intro g
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (shear n m) (tensor heat g),?_⟩
  apply SchwartzMap.ext
  intro p
  rw [restrictTotal_apply]
  change heat (transfer n m p - transfer n m p) * g p = _
  rw [sub_self,TensorWightman.QFT.Wightman.System.heat_zero,one_mul]

def middleTest (h : Test) : Joint n m →L[ℂ] Joint n m :=
  (restrictTotal n m).comp (tensorRight h)

lemma middleTest_apply (h : Test) (f : Joint n m) (p : Sides n m) :
    middleTest h f p = h (transfer n m p) * f p :=
  restrictTotal_apply _ _

lemma sharp_apply (f : RawTest n) (p : Points n) : sharp f p = conj (f p) := rfl
lemma sharp_sharp (f : RawTest n) : sharp (sharp f) = f := by
  apply SchwartzMap.ext
  intro p
  rw [sharp_apply,sharp_apply,starRingEnd_self_apply]

def three (f : RawTest n) (h : Test) (g : RawTest m) : Joint n m :=
  middleTest h (tensor (sharp f) g)

lemma three_apply (f : RawTest n) (h : Test) (g : RawTest m) (q : Sides n m) :
    three f h g q = h (transfer n m q) * (conj (f q.1) * g q.2) :=
  middleTest_apply _ _ _

def products (n m : ℕ) := {F : Joint n m | ∃ (f : Fin n → Test) (h : Test) (g : Fin m → Test),
  F = three (Lists.elementary f) h (Lists.elementary g)}

lemma products_dense (n m : ℕ) : Dense (Submodule.span ℂ (products n m) : Set (Joint n m)) := by
  apply Tests.dense_of_zero
  intro T hT
  have he (h : Test) : T.comp (middleTest h) = 0 := by
    let H := T.comp (middleTest h)
    have ht (f : Fin n → Test) :
        H.comp (tensorRight (sharp (Lists.elementary f))) = 0 := by
      apply ContinuousLinearMap.ext_on (Lists.elem_dense m)
      rintro _ ⟨g,rfl⟩
      exact hT _ ⟨f,h,g,rfl⟩
    have ha (g : RawTest m) : (H.comp (tensorLeft g)).comp sharp = 0 := by
      apply ContinuousLinearMap.ext_on (Lists.elem_dense n)
      rintro _ ⟨f,rfl⟩
      exact congrArg (fun A : RawTest m →L[ℂ] ℂ => A g) (ht f)
    apply Tests.tensor_zero
    intro f g
    rw [← sharp_sharp f]
    exact congrArg (fun A : RawTest n →L⋆[ℂ] ℂ => A (sharp f)) (ha g)
  have hz : T.comp (restrictTotal n m) = 0 := by
    apply Tests.tensor_zero
    intro h g
    exact congrArg (fun A : Kernel n m => A g) (he h)
  ext F
  obtain ⟨g,rfl⟩ := restrictTotal_onto n m F
  exact congrArg (fun A : S (Four × Sides n m) →L[ℂ] ℂ => A g) hz

end SpinGap.Pilot.Multi
