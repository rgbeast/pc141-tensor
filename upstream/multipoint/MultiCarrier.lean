module

public import MultiMatrix

@[expose] public section

/-! Uncentered carriers on both sides, stable under middle derivatives and finite sums. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Multi
open Profile Tube
open Diagonal Wightman.System
variable {n m : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {R : Resolution E} {o : Vacuum.State E} {K H : Blocks (n+1) (m+1)}
open Carriers

def chamberMom (n m : ℕ) : Set (Sides n m) := (Cone.cone n) ×ˢ (Cone.cone m)
lemma chamber_closed (n m : ℕ) : IsClosed (chamberMom n m) :=
  (Cone.cone_closed _).prod (Cone.cone_closed _)

lemma Admits.support (h : Admits R o K) (b c : Bool) :
    OnCompact (chamberMom (n+1) (m+1)) (K b c) := by
  let S := {p : Four | Intervals.forward p}
  have hc : IsClosed S := isClosed_le continuous_snd.norm continuous_fst
  have hl := Insertion.all_inter Finset.univ
    (B := fun k => (leftGap (n := n+1) k (m+1)) ⁻¹' S)
    (fun _ => hc.preimage (leftGap _ _).continuous)
    (fun k => Insertion.internal_carrier (h.insideL b c k).dense)
  have hr := Insertion.all_inter Finset.univ
    (B := fun k => (rightGap (n+1) (m := m+1) k) ⁻¹' S)
    (fun _ => hc.preimage (rightGap _ _).continuous)
    (fun k => Insertion.internal_carrier (h.insideR b c k).dense)
  simp only [Finset.mem_univ,forall_true_left] at hl hr
  exact compact_inter hl hr ((Cone.cone_closed _).preimage continuous_fst)
    ((Cone.cone_closed _).preimage continuous_snd)

lemma Admits.agree (h : Admits R o K) (b c : Bool) {f g : Joint (n+1) (m+1)}
    (he : ∀ q ∈ chamberMom (n+1) (m+1), ⇑f =ᶠ[𝓝 q] ⇑g) :
    K b c f = K b c g :=
  germ_eq (h.support b c) (chamber_closed _ _) he

def multMiddle (n m : ℕ) (u : Residual.Form Four) : MiddleMap n m where
  L := Pilot.Joint.mult (u.comp (transfer n m))
  test k := by
    refine ⟨Pilot.Joint.mult u k,fun f g => ?_⟩
    apply SchwartzMap.ext
    intro p
    rw [Pilot.Joint.mult_apply,triple,three_apply,triple,three_apply,
      Pilot.Joint.mult_apply,ContinuousLinearMap.comp_apply]
    ring
  commute ρ h F := by
    apply SchwartzMap.ext
    intro p
    rw [Pilot.Joint.mult_apply,Insertion.Bump.apply_eq,Insertion.Bump.apply_eq,
      Pilot.Joint.mult_apply,smul_mul_assoc]

def scaleMiddle (n m : ℕ) (z : ℂ) : MiddleMap n m where
  L := z • ContinuousLinearMap.id ℂ _
  test k := by
    refine ⟨z • k,fun f g => ?_⟩
    apply SchwartzMap.ext
    intro p
    change (z • triple f k g : Joint n m) p = _
    rw [smul_apply,triple,three_apply,triple,three_apply,smul_apply]
    simp [mul_assoc]
  commute ρ h F := by
    apply SchwartzMap.ext
    intro p
    change (z • h.apply ρ F : Joint n m) p = h.apply ρ (z • F) p
    rw [smul_apply,Insertion.Bump.apply_eq,Insertion.Bump.apply_eq,
      smul_apply,smul_comm]

lemma Admits.scale (h : Admits R o K) (z : ℂ) : Admits R o (z • K) := by
  have he : z • K = Multi.pre (scaleMiddle _ _ z) K := by
    funext b c
    apply ContinuousLinearMap.ext
    intro f
    exact (_root_.map_smul (K b c) z f).symm
  rw [he]
  exact h.pre _

lemma Admits.sub (h : Admits R o K) (k : Admits R o H) : Admits R o (K-H) := by
  have he := k.scale (-1)
  rw [show (-1 : ℂ) • H = -H from _root_.neg_one_smul ℂ H] at he
  rw [sub_eq_add_neg]
  exact h.plus he

lemma admits_zero : Admits R o (0 : Blocks (n+1) (m+1)) := by
  constructor <;> intros <;> intro f h g <;> exact ⟨0,0,0,by intro h b; simp⟩

lemma admits_sum {I : Type} (F : I → Blocks (n+1) (m+1)) (s : Finset I)
    (h : ∀ i, Admits R o (F i)) : Admits R o (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact admits_zero
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).plus ih

theorem admits_adjust (F : Jet (Blocks (n+1) (m+1))) (h : ∀ i j k, Admits R o (F i j k))
    (i j k : Flux.Ix) : Admits R o (adjust F i j k) := by
  have hd (i j k : Flux.Ix) : Admits R o (diagonalPart F i j k) := by
    unfold diagonalPart
    split
    · exact admits_sum _ _ (fun l => h i l l)
    · exact admits_zero
  exact ((h i j k).sub (h j i k)).sub (((hd i j k).sub (hd j i k)).scale _)

end SpinGap.Pilot.Multi
