module

public import MultiSpectralFilter

@[expose] public section

/-! Translate an arbitrary gap of a flagged product and keep the same vectors for both adjacent flags. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Wightman.System
open TensorWightman.QFT.Wightman.System (all_dual pick shifted smear suffix translate_letters)
open Profile Tube Multi
open Modulation (Test)
open Lists (Cut)
open Tests (tensor tensorRight tensorLeft atSlice)
open Schwartz (S)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : System d L} {n m l : ℕ}

variable (i : Fin n → L) (a : L) (j : Fin m → L)
variable (f : Fin n → Test) (h : Test) (g : Fin m → Test)
open Insertion (matrix)

def leftGap (k : Fin n) (m : ℕ) : Sides n m →L[ℝ] Four :=
  (pick k).comp (ContinuousLinearMap.fst ℝ _ _)
def rightGap (n : ℕ) (k : Fin m) : Sides n m →L[ℝ] Four :=
  (pick k).comp (ContinuousLinearMap.snd ℝ _ _)

def triple := three (Lists.elementary f) h (Lists.elementary g)

lemma right_oscillation (k : Fin m) (x : H4) {g' : Fin m → Test}
    (he : ∀ p, Lists.simple g' p =
      character (dual x) (Lists.sums p k) * Lists.simple g p) :
    Multi.oscillate (rightGap n k) (triple f h g) x = triple f h g' := by
  apply SchwartzMap.ext
  intro p
  rw [oscillate_apply,triple,three_apply,triple,three_apply]
  have hh : Lists.elementary g' p.2 = character (dual x) (p.2 k) * Lists.elementary g p.2 := by
    have he' := he ((Lists.gaps m).symm p.2)
    change _ = character _ (Lists.gaps m ((Lists.gaps m).symm p.2) k) * _ at he'
    rw [(Lists.gaps m).apply_symm_apply] at he'
    exact he'
  rw [hh,show rightGap n k p = p.2 k from rfl]
  ring

lemma left_oscillation (k : Fin n) (x : H4) {f' : Fin n → Test}
    (he : ∀ p, Lists.simple f' p =
      character (-dual x) (Lists.sums p k) * Lists.simple f p) :
    Multi.oscillate (leftGap k m) (triple f h g) x = triple f' h g := by
  apply SchwartzMap.ext
  intro p
  rw [oscillate_apply,triple,three_apply,triple,three_apply]
  have hh : Lists.elementary f' p.1 = character (-dual x) (p.1 k) * Lists.elementary f p.1 := by
    have he' := he ((Lists.gaps n).symm p.1)
    change _ = character _ (Lists.gaps n ((Lists.gaps n).symm p.1) k) * _ at he'
    rw [(Lists.gaps n).apply_symm_apply] at he'
    exact he'
  rw [hh,show leftGap k m p = p.1 k from rfl,Corr.neg_character,map_mul,starRingEnd_self_apply]
  ring

omit [CompleteSpace E] in
lemma move_back (U : Action E) (q : Four) (u v : E) : ⟪U.T (-q) u,v⟫_ℂ = ⟪u,U.T q v⟫_ℂ := by
  have he : U.trans q * U.trans (-q) = U.trans 0 := by
    apply U.faithful
    · rw [U.lin_prod,U.lin_trans,U.lin_trans,U.lin_trans]
      rfl
    · rw [U.shift_prod,U.shift_trans,U.shift_trans,U.shift_trans,U.lin_trans]
      simp
  have ht : U.T q (U.T (-q) u) = u := by
    change (U.U (U.trans q)).comp (U.U (U.trans (-q))) u = _
    rw [← U.product,he]
    exact U.at_zero _
  exact ((U.inner (U.trans q) (U.T (-q) u) v).symm).trans
    (congrArg (fun z => ⟪z,U.T q v⟫_ℂ) ht)

lemma self_project (W : System d L) (b : Bool) (u v : W.domain) :
    ⟪(W.project b u : E),(v:E)⟫_ℂ = ⟪(u:E),(W.project b v : E)⟫_ℂ := by
  cases b
  · rfl
  · exact d.o.symmetric _ _

def adjointAt (W : System d L) (a : L) (h : Test) :=
  W.field (W.adjointLabel a) (Corr.adj (smear h))

lemma field_move (u v : W.domain) :
    ⟪(u:E),(W.field a (smear h) v : E)⟫_ℂ = ⟪(W.adjointAt a h u : E),(v:E)⟫_ℂ := by
  rw [← inner_conj_symm,W.adjoint,inner_conj_symm]
  rfl

lemma triple_value (hw : W.Fixed) (b c : Bool) :
    W.flagged i a j b c (triple f h g) =
      ⟪(W.project b (W.lettersAt i f) : E),
        (W.field a (smear h) (W.project c (W.lettersAt j g)) : E)⟫_ℂ :=
  flagged_elements i a j hw b c f h g

lemma right_adjacent (hw : W.Fixed) (b : Bool) (j : Fin (m+1) → L) (g : Fin (m+1) → Test) :
    ∃ u v : E, ∀ c x,
      W.flagged i a j b c (Multi.oscillate (rightGap n 0) (triple f h g) x) =
      ⟪u,d.spectral.A.T (dual x) (Vacuum.State.slot d.o c v)⟫_ℂ := by
  refine ⟨W.adjointAt a h (W.project b (W.lettersAt i f)),W.lettersAt j g,fun c x => ?_⟩
  have ho := right_oscillation f h g 0 x (g' := Modulation.translate x ∘ g) (fun p => by
    rw [Lists.sums_zero,shifted])
  rw [ho,triple_value i a j _ _ _ hw,field_move,project_coe]
  have ht : (W.lettersAt j (Modulation.translate x ∘ g) : E) =
      d.spectral.A.T (dual x) (W.lettersAt j g) := translate_letters hw x j g
  rw [ht]
  cases c
  · rfl
  · let U := d.spectral.A.T (dual x)
    have he := Vacuum.State.commute d.o U (d.spectral.invariant _) (d.spectral.A.inner _ d.o.Ω) (W.lettersAt j g)
    change U ((W.lettersAt j g : E) - d.o.P _) = U _ - d.o.P _ at he
    rw [map_sub,sub_right_inj] at he
    exact congrArg (fun z => ⟪(W.adjointAt a h (W.project b (W.lettersAt i f)) : E),z⟫_ℂ) he.symm

lemma left_adjacent (hw : W.Fixed) (c : Bool) (i : Fin (n+1) → L) (f : Fin (n+1) → Test) :
    ∃ u v : E, ∀ b x,
      W.flagged i a j b c (Multi.oscillate (leftGap 0 m) (triple f h g) x) =
      ⟪u,d.spectral.A.T (dual x) (Vacuum.State.slot d.o b v)⟫_ℂ := by
  refine ⟨W.lettersAt i f,W.field a (smear h) (W.project c (W.lettersAt j g)),fun b x => ?_⟩
  obtain ⟨y,hy⟩ := all_dual (-dual x)
  have ho := left_oscillation f h g 0 x (f' := Modulation.translate y ∘ f) (fun p => by
    rw [Lists.sums_zero,shifted,hy])
  rw [ho,triple_value i a j _ _ _ hw,self_project,project_coe]
  have ht : (W.lettersAt i (Modulation.translate y ∘ f) : E) =
      d.spectral.A.T (dual y) (W.lettersAt i f) := translate_letters hw y i f
  rw [ht,hy,move_back]

lemma right_motion (hw : W.Fixed) (b c : Bool) (k : Fin m) :
    ∃ u v : E, ∀ x, W.flagged i a j b c (Multi.oscillate (rightGap n k) (triple f h g) x) =
      ⟪u,d.spectral.A.T (dual x) v⟫_ℂ := by
  let w := W.project c (W.adjointAt a h (W.project b (W.lettersAt i f)))
  obtain ⟨u,v,hv⟩ := suffix hw j g k w
  refine ⟨u,v,fun x => ?_⟩
  obtain ⟨g',he,ht⟩ := hv x
  rw [right_oscillation f h g k x he,triple_value i a j _ _ _ hw,field_move,← self_project]
  exact ht

lemma left_motion (hw : W.Fixed) (b c : Bool) (k : Fin n) :
    ∃ u v : E, ∀ x, W.flagged i a j b c (Multi.oscillate (leftGap k m) (triple f h g) x) =
      ⟪u,d.spectral.A.T (dual x) v⟫_ℂ := by
  let w := W.project b (W.field a (smear h) (W.project c (W.lettersAt j g)))
  obtain ⟨u,v,hv⟩ := suffix hw i f k w
  refine ⟨v,u,fun x => ?_⟩
  obtain ⟨y,hy⟩ := all_dual (-dual x)
  obtain ⟨f',he,ht⟩ := hv y
  rw [hy] at ht
  rw [left_oscillation f h g k x (hy ▸ he),triple_value i a j _ _ _ hw,self_project,
    ← inner_conj_symm]
  change conj ⟪(w : E),(W.letters i (smear ∘ f') : E)⟫_ℂ = _
  rw [ht,inner_conj_symm,move_back]

end SpinGap.Pilot.Wightman.System
