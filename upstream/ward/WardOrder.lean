module

public import WardPoints
public import MultiConfig

@[expose] public section

/-! Small nonzero relative times select an ordered reading. The same
labeled configuration describes the insertion on both sides. -/
open MeasureTheory Set Filter Topology Function
open scoped Real InnerProductSpace
noncomputable section
namespace SpinGap.Pilot.ChargeBoundary
open Profile Tube
variable {n : ℕ}

open Multi (gaps ordered)

def orderAt (t : ℝ) := decide (t < 0)

lemma new_gap (i : Fin n) (y : Points n) (t : ℝ) (x : Space3) :
    (splitGap i (orderAt t) y (t,x) i.succ).1 = |t| := by
  have hz : put i false 0 y i.succ = 0 := put_here i false _ _
  rw [splitGap,Pi.add_apply,hz,zero_add,shiftGap,Pi.sub_apply]
  rcases lt_or_ge t 0 with h|h
  · rw [abs_of_neg h,show orderAt t = true by simp [orderAt,h]]
    have hn : slot i true ≠ i.succ := Fin.castSucc_lt_succ.ne
    have he : next (slot i true) = some i.succ := (next_some _ _).mpr rfl
    simp [spike,hn,he]
  rw [abs_of_nonneg h,show orderAt t = false by simp [orderAt,not_lt.mpr h]]
  simp [spike,slot,next_some]

lemma old_gap (i j : Fin n) (o : Bool) (y : Points n) {t : ℝ}
    (ht : |t| < (y j).1) (x : Space3) :
    0 < (splitGap i o y (t,x) (i.succ.succAbove j)).1 := by
  have he : put i false 0 y (i.succ.succAbove j) = y j := put_other i false 0 y j
  have hp := abs_lt.mp ht
  rw [splitGap,Pi.add_apply,he,shiftGap,Pi.sub_apply,Prod.fst_add,Prod.fst_sub,spike,spike]
  split_ifs <;> simp only [Prod.fst_zero] <;> linarith

lemma split_pos (i : Fin n) {y : Points n} {t : ℝ} (hn : t ≠ 0)
    (ht : ∀ j, |t| < (y j).1) (x : Space3) :
    splitGap i (orderAt t) y (t,x) ∈ positive (n+1) := by
  change ∀ j, 0 < (splitGap i (orderAt t) y (t,x) j).1
  rw [Fin.forall_iff_succAbove i.succ]
  exact ⟨by rw [new_gap]; exact abs_pos.mpr hn,fun j => old_gap i j _ y (ht j) x⟩

lemma time_room {y : Points n} (h : y ∈ positive n) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ j, |t| < (y j).1 :=
  eventually_all.mpr fun j => continuous_id.abs.continuousAt.eventually
    (gt_mem_nhds (by simpa using! h j : |id (0:ℝ)| < (y j).1))

open Multi
open Fields (Args)
variable {X Y Tag : Type} {r : Tag → ℕ}

lemma map_put (f : X → Y) (i : Fin n) (o : Bool) (a : X) (u : Fin n → X) :
    f ∘ put i o a u = put i o (f a) (f ∘ u) := by
  funext j
  by_cases hj : j = slot i o
  · subst j
    rw [comp_apply,put_here,put_here]
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
  rw [comp_apply,put_other,put_other,comp_apply]

lemma tab_sum (g : Fin n → X) : tab g = ∑ j, ({g j} : Multiset X) := by
  induction n with
  | zero => simp [tab]
  | succ m ih =>
    rw [tab_succ,ih,Fin.sum_univ_succ]
    rfl

lemma pack_put (i : Fin n) (o : Bool) (a : Args r) (u : Fin n → Args r)
    (w : Four) (q : Points n) :
    pack (put i o a u) (put i o w q) = pack u q + {(a,w)} := by
  rw [pack,pack,tab_sum,tab_sum,Fin.sum_univ_succAbove _ (slot i o),add_comm]
  simp only [put_here,put_other]

open Wightman
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {d : Last.Data E} {F : System d L}
    {i : Fin n} {a : Four} {q : Points n} {t : ℝ}

theorem density_schwinger (M : Multiplet F r) (hw : F.Fixed) (u : Fin n → Args r)
    (v : Args r) (i : Fin n) (hn : t ≠ 0) (ht : ∀ j, |t| < (gaps a q j).1) (x : Space3) :
    densityAt (F.scalar (put i (orderAt t) (M.label v) (M.label ∘ u)))
      i (orderAt t) (gaps a q) (axisTime t) x =
    M.schwinger (put i true v u) (expanded i true q (t,x)) := by
  have hp := split_pos i hn ht x
  rw [expanded_gaps] at hp
  have he : M.schwinger (put i (orderAt t) v u) (expanded i (orderAt t) q (t,x)) =
      M.schwinger (put i true v u) (expanded i true q (t,x)) := by
    apply M.independent_indexing hw
    rw [expanded,expanded,pack_put,pack_put]
  rw [← he,M.schwinger_ordered hw _ hp,density_value,expanded_gaps,← map_put]
  rfl

theorem density_evaluate (M : Multiplet F r) (hw : F.Fixed) (u : Fin n → Args r)
    (v : Args r) (i : Fin n) (hn : t ≠ 0) (ht : ∀ j, |t| < (gaps a q j).1) (x : Space3) :
    densityAt (F.scalar (put i (orderAt t) (M.label v) (M.label ∘ u)))
      i (orderAt t) (gaps a q) (axisTime t) x =
    M.evaluate (pack u q + {(v,q i + (t,x))}) := by
  rw [density_schwinger M hw u v i hn ht,expanded,← pack_put i true,M.evaluate_pack hw]

end SpinGap.Pilot.ChargeBoundary
