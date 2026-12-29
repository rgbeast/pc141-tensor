module

public import MultiSources

@[expose] public section

/-! Adjoin any stress tensor to the chosen field multiplet on its given common domain. -/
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

open Fields (Index)
variable (A : StressTensor W)

abbrev augmentedRank (r : Tag → ℕ) : Tag ⊕ Unit → ℕ := Sum.elim r Stress.rank

def original (u : Args r) : Args (augmentedRank r) := ⟨Sum.inl u.1,u.2⟩
def tensor (r : Tag → ℕ) (u : Args Stress.rank) : Args (augmentedRank r) :=
  ⟨Sum.inr u.1,u.2⟩

def components : Index (augmentedRank r) → L
  | ⟨Sum.inl i,j⟩ => M.C ⟨i,j⟩
  | ⟨Sum.inr i,j⟩ => A.multiplet.C ⟨i,j⟩

def adjoin : Multiplet W (augmentedRank r) where
  C := M.components A
  hermitian := by
    rintro ⟨i,j⟩
    cases i with
    | inl k => exact M.hermitian ⟨k,j⟩
    | inr k => exact A.multiplet.hermitian ⟨k,j⟩
  fixed := by
    rintro x ⟨i,j⟩
    cases i with
    | inl k => exact M.fixed x ⟨k,j⟩
    | inr k => exact A.multiplet.fixed x ⟨k,j⟩
  real := by
    rintro a t ⟨i,j⟩
    cases i with
    | inl k => exact M.real a t ⟨k,j⟩
    | inr k => exact A.multiplet.real a t ⟨k,j⟩

lemma original_label (u : Args r) :
    (M.adjoin A).label (original u) = M.label u := rfl

lemma tensor_label (u : Args Stress.rank) :
    (M.adjoin A).label (tensor r u) = A.multiplet.label u := rfl

lemma tensor_turn (a : Axis) (u : Args Stress.rank) :
    Corr.toTime a (tensor r u) = tensor r (Corr.toTime a u) := rfl

/-- A choice of the stress labels in a larger tensor family. This record
is constructed below for every M and A. -/
structure Contains where
  put : Args Stress.rank → Args r
  agrees : ∀ u, M.label (put u) = A.multiplet.label u
  intertwines : ∀ g u, Fields.act g (put u) = put (Fields.act g u)

def contains : (M.adjoin A).Contains A where
  put := tensor r
  agrees := M.tensor_label A
  intertwines := fun _ _ => rfl

def selfContains : A.multiplet.Contains A where
  put := id
  agrees := fun _ => rfl
  intertwines := fun _ _ => rfl

lemma delta_single (q : Four) : delta 1 (Pair.single q) = Pair.single q := by
  funext i
  rw [Subsingleton.elim i 0,delta_first,gaps_zero]

lemma os_single (hw : W.Fixed) (u : Args r) {q : Four} (hq : 0 < q.1) :
    M.os (single u q) = W.oneField (M.label u) q := by
  have hp : delta 1 (Pair.single q) ∈ positive 1 := by
    rw [delta_single]
    exact fun _ => hq
  rw [single,← pack_one,M.os_pack hw _ hp,delta_single]
  rfl

variable {M A} (J : M.Contains A)

lemma Contains.atTime (hw : W.Fixed) (u : Args Stress.rank) {q : Four} (hq : 0 < q.1) :
    M.os (single (J.put u) q) = A.state u q := by
  rw [M.os_single hw _ hq,J.agrees]
  rfl

lemma Contains.rotate (hw : W.Fixed) (a : Axis) (u : Args Stress.rank) {q : Four}
    (hq : 0 < q.1) :
    M.os (single (Corr.toTime a (J.put u)) q) = A.state (Corr.toTime a u) q := by
  unfold Corr.toTime Fields.turn
  rw [J.intertwines,J.atTime hw _ hq]

end SpinGap.Pilot.Wightman.Multiplet
