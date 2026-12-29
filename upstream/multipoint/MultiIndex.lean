module

public import MultiCarrier

@[expose] public section

/-! Return both gap lists to the end-to-end criterion in its fixed momentum order. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Multi
open Profile Tube
open Lists (Cut)
open Wightman.System (leftGap rightGap)
open Intervals (Bundle)
variable {n m l : ℕ} (D : Cut n m l)

lemma join_at (k : Fin l) :
    (∃ i, ∀ x y, D.join (X := Four) x y k = x i) ∨
    (∃ j, ∀ x y, D.join (X := Four) x y k = y j) := by
  induction D with
  | start m => exact Or.inr ⟨k,fun _ _ => rfl⟩
  | step C ih =>
    rcases ih k with ⟨i,hi⟩|⟨j,hj⟩
    · exact Or.inl ⟨i.succ,fun x y => hi (Fin.tail x) (Fin.cons (x 0) y)⟩
    · cases j using Fin.cases with
      | zero => exact Or.inl ⟨0,fun x y => hj (Fin.tail x) (Fin.cons (x 0) y)⟩
      | succ j => exact Or.inr ⟨j,fun x y => hj (Fin.tail x) (Fin.cons (x 0) y)⟩

lemma prod_join (f : Four → Four → ℂ) (x p : Points n) (y q : Points m) :
    (∏ i, f (D.join x y i) (D.join p q i)) =
    (∏ i, f (x i) (p i)) * ∏ i, f (y i) (q i) := by
  induction D with
  | start m => simp [Cut.join]
  | step C ih =>
    rw [Cut.join,Cut.join,ih,Fin.prod_univ_succ (fun i => f (x i) (p i))]
    conv_lhs => rhs; rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,Fin.tail]
    ring

def arrange : Sides (n+1) (m+1) ≃L[ℝ] Bundle l :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun q => ((q.2 0,q.1 0),D.split.symm (Fin.tail q.1,Fin.tail q.2))
    invFun := fun p => (Fin.cons p.1.2 (D.split p.2).1,Fin.cons p.1.1 (D.split p.2).2)
    left_inv := by intro q; simp
    right_inv := by intro p; simp
    map_add' := by
      intro p q
      exact Prod.ext rfl (map_add D.split.symm (Fin.tail p.1,Fin.tail p.2)
        (Fin.tail q.1,Fin.tail q.2))
    map_smul' := by
      intro c p
      exact Prod.ext rfl (_root_.map_smul D.split.symm c (Fin.tail p.1,Fin.tail p.2)) }

lemma arrange_apply (q : Sides (n+1) (m+1)) :
    arrange D q = ((q.2 0,q.1 0),D.join (Fin.tail q.1) (Fin.tail q.2)) := rfl

lemma arrange_inner (k : Fin l) :
    (∃ i : Fin n, (Insertion.inside k).comp (arrange D).toContinuousLinearMap = leftGap i.succ (m+1)) ∨
    (∃ j : Fin m, (Insertion.inside k).comp (arrange D).toContinuousLinearMap = rightGap (n+1) j.succ) := by
  rcases join_at D k with ⟨i,hi⟩|⟨j,hj⟩
  · exact Or.inl ⟨i,ContinuousLinearMap.ext (fun p => hi (Fin.tail p.1) (Fin.tail p.2))⟩
  · exact Or.inr ⟨j,ContinuousLinearMap.ext (fun p => hj (Fin.tail p.1) (Fin.tail p.2))⟩

lemma arrange_cone {q : Sides (n+1) (m+1)} (hq : q ∈ chamberMom (n+1) (m+1)) :
    arrange D q ∈ Vacuum.allMomenta l := by
  refine ⟨hq.2 0,hq.1 0,fun k => ?_⟩
  change Intervals.forward (D.join (Fin.tail q.1) (Fin.tail q.2) k)
  rcases join_at D k with ⟨i,hi⟩|⟨j,hj⟩
  · rw [hi]; exact hq.1 i.succ
  · rw [hj]; exact hq.2 j.succ

open Diagonal Insertion Schwartz
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {R : Resolution E} {o : Vacuum.State E}
    {K : Blocks (n+1) (m+1)}

def back : S (Bundle l) →L[ℂ] Joint (n+1) (m+1) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (arrange D)

lemma carry_products {T : Bool → Kernel (n+1) (m+1)} {slot : Bool → E → E}
    (ρ : Gap l) (h : Fits R (ρ.comp (arrange D).toContinuousLinearMap) T slot) :
    Dense (Products R ρ (fun b => (T b).comp (back D)) slot) := by
  let L := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (F := ℂ) (arrange D).symm
  have hs : Surjective L := by
    intro f
    exact ⟨back D f,SchwartzMap.ext (fun p => congrArg f ((arrange D).apply_symm_apply p))⟩
  apply (hs.denseRange.dense_image L.continuous h.dense).mono
  rintro _ ⟨f,⟨r,u,v,hf⟩,rfl⟩
  refine ⟨r,u,v,fun k b => ?_⟩
  have he : back D (k.apply ρ (L f)) = k.apply (ρ.comp (arrange D).toContinuousLinearMap) f := by
    apply SchwartzMap.ext
    intro q
    change k.apply ρ (L f) (arrange D q) = _
    rw [Bump.apply_eq,Bump.apply_eq]
    exact congrArg (k.val (ρ (arrange D q)) • ·) (congrArg f ((arrange D).symm_apply_apply q))
  rw [ContinuousLinearMap.comp_apply,he,hf]

def Admits.translated (h : Admits R o K) : Translated R o l where
  W b c := (K b c).comp (back D)
  left_matrix c := carry_products D _ (h.left c)
  right_matrix b := carry_products D _ (h.right b)
  internal_matrix b c k := by
    apply carry_products
    rcases arrange_inner D k with ⟨i,hi⟩ | ⟨j,hj⟩
    · rw [hi]
      exact h.insideL b c _
    · rw [hj]
      exact h.insideR b c _

end SpinGap.Pilot.Multi
