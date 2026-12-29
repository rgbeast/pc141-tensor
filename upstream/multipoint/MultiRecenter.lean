module

public import MultiDerivative

@[expose] public section

/-! Place the stress field at the origin and identify the unprojected Euclidean value. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Multi
open Profile Tube
open Fields (Args)
open TensorWightman.QFT.Wightman.System (prepend)
variable {n m : ℕ} {Tag : Type} {r : Tag → ℕ}

lemma pack_cons (w : Args r) (v : Fin m → Args r) (y : Points m) :
    pack (Fin.cons w v) (prepend 0 y) = single w 0 + pack v y := by
  rw [pack,tab_succ]
  rfl

def leftOffset (s : ℝ) (q : Four) : Four := (s/2+q.1,-q.2)
def rightOffset (s : ℝ) (q : Four) : Four := (s/2-q.1,-q.2)

lemma pair_relative (F G : Config r) (s : ℝ) (q : Four) :
    translate (-q) (pair s F G) =
      theta (translate (leftOffset s q) F) + translate (rightOffset s q) G := by
  rw [pair,delay,translate_add,translate_translate]
  have ht : ((s/2,0) : Four) + -q = rightOffset s q := by
    apply Prod.ext <;> simp [rightOffset,sub_eq_add_neg]
  rw [ht]
  congr 1
  unfold theta translate
  rw [change_comp,change_comp,change_comp]
  apply congrArg (fun g => change (Fields.T ∘ Fields.adj) g F)
  funext z
  apply Prod.ext <;> simp [TensorWightman.QFT.Corr.rt,leftOffset]
  ring

lemma abs_delta (z : Four) (x : Points (n+1)) :
    delta (n+1) (fun i => x i + z) =
    prepend (x 0 + z) (Fin.tail (delta (n+1) x)) := by
  rw [delta_first,delta_first x,gaps_shift]
  funext k
  cases k using Fin.cases with
  | zero => rw [gaps_zero]; rfl
  | succ k => exact (gaps_succ _ _ _).trans (gaps_succ _ _ _).symm

lemma left_delta (s : ℝ) (q : Four) (x : Points (n+1)) :
    delta (n+1) (fun i => x i + leftOffset s q) = leftList s (delta (n+1) x) q := by
  rw [abs_delta,leftList,show delta (n+1) x 0 = x 0 from jump_zero x]
  simp [fromLeftGap,leftOffset,add_assoc,sub_eq_add_neg]
  rfl

lemma right_delta (s : ℝ) (q : Four) (x : Points (n+1)) :
    delta (n+1) (fun i => x i + rightOffset s q) = rightList s (delta (n+1) x) q := by
  rw [abs_delta,rightList,show delta (n+1) x 0 = x 0 from jump_zero x]
  simp [fromRightGap,rightOffset,add_assoc,sub_eq_add_neg]
  rfl

end SpinGap.Pilot.Multi

namespace SpinGap.Pilot.Wightman.Multiplet
open TensorWightman.QFT.Wightman.Multiplet (reflected)
open Profile Tube
open Multi
open Fields (Args turn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : Wightman.System d L} {n : ℕ}
    {Tag : Type} {r : Tag → ℕ} (M : Wightman.Multiplet W r)
open TensorWightman.QFT.Wightman.System (prepend)
open SpinGap.Pilot.Wightman.System (wickTest wickPair)
variable {m l : ℕ}

lemma prepend_label (v : Fin m → Args r) (w : Args r) :
    M.label ∘ Fin.cons w v = Fin.cons (M.label w) (M.label ∘ v) := by
  funext k
  cases k using Fin.cases <;> rfl

set_option maxHeartbeats 800000 in
theorem bare_value (hw : W.Fixed) (u : Fin n → Args r) (w : Args r) (v : Fin m → Args r)
    {x : Points n} {y : Points m} (hx : delta n x ∈ positive n) (hy : delta m y ∈ positive m) :
    W.bare (M.label ∘ u) (M.label w) (M.label ∘ v) (wickPair (delta n x) (delta m y)) =
      M.evaluate (theta (pack u x) + pack v y + single w 0) := by
  let D := Lists.Cut.atLength n (m+1)
  have hz : gaps unitTime (D.join (Corr.rt ∘ x) (prepend 0 y)) ∈ positive _ := by
    rw [seam,zero_prepend]
    exact D.strict hx (System.ready_zero hy)
  rw [add_assoc,add_comm (pack v y),← pack_cons,theta_pack,← pack_join D,M.evaluate_pack hw]
  erw [M.schwinger_ordered hw _ hz]
  rw [seam,zero_prepend]
  unfold System.bare
  rw [System.between_value _ _ _ _ hw hx hy]
  change _ = value (W.scalar (M.label ∘ reflected D u (Fin.cons w v))) (D.fuse (delta n x) (prepend 0 (delta m y)))
  rw [M.labels,M.prepend_label]

lemma relative_value (hw : W.Fixed) (s : ℝ) (q : Four) (F G : Config r) (w : Args r) :
    M.evaluate (Multi.pair s F G + single w q) =
    M.evaluate (theta (Multi.translate (leftOffset s q) F) +
      Multi.translate (rightOffset s q) G + single w 0) := by
  rw [← M.eval_all_translate hw _ (-q),translate_add,translate_single,add_neg_cancel,pair_relative]

end SpinGap.Pilot.Wightman.Multiplet
