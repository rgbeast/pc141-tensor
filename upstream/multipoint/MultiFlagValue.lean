module

public import MultiRecenter

@[expose] public section

/-! All vacuum projections at the Euclidean insertion, including empty words. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Wightman.Multiplet
open Profile Tube
open Multi
open Fields (Args turn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : Wightman.System d L} {n : ℕ}
    {Tag : Type} {r : Tag → ℕ} (M : Wightman.Multiplet W r)
open SpinGap.Pilot.Wightman.System (wickTest wickPair)
open TensorWightman.QFT.Wightman.System (sharp)
variable {m : ℕ}

def pick (b : Bool) (z : ℂ) : ℂ := if b then z else 1

def noArgs (r : Tag → ℕ) : Fin 0 → Args r := fun k => Fin.elim0 k

lemma no_events : delta 0 0 ∈ positive 0 := fun k => Fin.elim0 k

lemma label_none : M.label ∘ noArgs r = (0 : Fin 0 → L) := Subsingleton.elim _ _

lemma bare_left_empty (hw : W.Fixed) (w : Args r) (v : Fin m → Args r)
    {y : Points m} (hy : delta m y ∈ positive m) :
    W.bare (n := 0) 0 (M.label w) (M.label ∘ v)
      (Tests.tensor Lists.one (wickTest (delta m y))) =
      M.evaluate (theta 0 + pack v y + single w 0) := by
  have h := M.bare_value hw (noArgs r) w v no_events hy
  rw [pack_zero,M.label_none,wickPair,System.wick_empty,System.sharp_one] at h
  exact h

lemma bare_right_empty (hw : W.Fixed) (u : Fin n → Args r) (w : Args r)
    {x : Points n} (hx : delta n x ∈ positive n) :
    W.bare (m := 0) (M.label ∘ u) (M.label w) 0
      (Tests.tensor (sharp (wickTest (delta n x))) Lists.one) =
      M.evaluate (theta (pack u x) + 0 + single w 0) := by
  have h := M.bare_value hw u w (noArgs r) hx no_events
  rw [pack_zero,M.label_none,wickPair,System.wick_empty] at h
  exact h

lemma bare_both_empty (hw : W.Fixed) (w : Args r) :
    W.bare (n := 0) (m := 0) 0 (M.label w) 0 (Tests.tensor Lists.one Lists.one) =
      M.evaluate (theta 0 + 0 + single w 0) := by
  have h := M.bare_left_empty hw w (noArgs r) no_events
  rw [pack_zero,M.label_none,System.wick_empty] at h
  exact h

lemma positive_expected (hw : W.Fixed) (u : Fin n → Args r)
    {x : Points n} (hx : delta n x ∈ positive n) :
    W.expected (M.label ∘ u) (wickTest (delta n x)) = M.evaluate (pack u x) := by
  rw [M.evaluate_pack hw,M.schwinger_time hw u hx]
  rfl

lemma positive_star (hw : W.Fixed) (u : Fin n → Args r)
    {x : Points n} (hx : delta n x ∈ positive n) :
    W.starExpected (M.label ∘ u) (sharp (wickTest (delta n x))) = conj (M.evaluate (pack u x)) := by
  rw [System.star_on_wick,M.evaluate_pack hw,M.schwinger_time hw u hx]
  rfl

theorem flagged_value (hw : W.Fixed) (u : Fin n → Args r) (w : Args r) (v : Fin m → Args r)
    {x : Points n} {y : Points m} (hx : delta n x ∈ positive n) (hy : delta m y ∈ positive m)
    (b c : Bool) :
    W.flagged (M.label ∘ u) (M.label w) (M.label ∘ v) b c (wickPair (delta n x) (delta m y)) =
      (conj (pick b (M.evaluate (pack u x))) * pick c (M.evaluate (pack v y))) *
        M.evaluate (theta (slot b (pack u x)) + slot c (pack v y) + single w 0) := by
  cases b <;> cases c <;> simp only [pick,slot,ite_true,Bool.false_eq_true,ite_false,
    map_one,one_mul,mul_one,System.flagged]
  · exact M.bare_value hw u w v hx hy
  · rw [wickPair,fromRight_eval,M.bare_right_empty hw u w hx,M.positive_expected hw v hy,mul_comm]
  · rw [wickPair,fromLeft_eval,M.bare_left_empty hw w v hy,M.positive_star hw u hx]
  · rw [wickPair,fromLeft_eval,fromRight_eval,M.bare_both_empty hw w,
      M.positive_star hw u hx,M.positive_expected hw v hy]
    ring

lemma translated_pack (z : Four) (u : Fin n → Args r) (x : Points n) :
    Multi.translate z (pack u x) = pack u (fun i => x i + z) := change_pack id _ u x

theorem flag_moved (hw : W.Fixed) (u : Fin (n+1) → Args r) (w : Args r)
    (v : Fin (m+1) → Args r) {x : Points (n+1)} {y : Points (m+1)}
    (hx : delta (n+1) x ∈ positive _) (hy : delta (m+1) y ∈ positive _)
    (b c : Bool) {s : ℝ} {q : Four} (hs : 2 ≤ s) (hq : |q.1| < 1) :
    W.flagged (M.label ∘ u) (M.label w) (M.label ∘ v) b c
        (atOrigin s (delta (n+1) x) (delta (m+1) y) q) =
      (conj (pick b (M.evaluate (pack u x))) * pick c (M.evaluate (pack v y))) *
        M.evaluate (Multi.pair s (slot b (pack u x)) (slot c (pack v y)) + single w q) := by
  obtain ⟨hl,hr⟩ := positive_lists hx hy hs hq
  rw [← left_delta] at hl
  rw [← right_delta] at hr
  have h := M.flagged_value hw u w v hl hr b c
  rw [left_delta,right_delta,← translated_pack,← translated_pack,
    M.eval_all_translate hw,M.eval_all_translate hw,slot_translate,slot_translate] at h
  rw [M.relative_value hw]
  exact h

end SpinGap.Pilot.Wightman.Multiplet
