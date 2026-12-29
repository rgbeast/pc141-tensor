module

public import MultiCable

@[expose] public section

/-! Identify the middle-field kernel on product tests and on Euclidean exponential germs. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Wightman.System
open TensorWightman.QFT.Wightman.System (flip glued_apply heat_zero positionTest
    position_germ positionsAtZero prepend push_expected sharp slice_eq zero_carrier zero_cont
    zero_total)
open Profile Tube Multi
open Modulation (Test)
open Lists (Cut)
open Tests (tensor tensorRight tensorLeft atSlice)
open Schwartz (S)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : System d L} {n m l : ℕ}

variable (D : Cut n (m+1) l)
variable (W : System d L) (i : Fin n → L) (a : L) (j : Fin m → L)

def between : Multi.Kernel n m :=
  ((innerSL ℂ d.o.Ω).comp (W.positions (W.stitch D i (Fin.cons a j)))).comp
    (insertCommon D)

def bare := W.between (Cut.atLength n (m+1)) i a j

variable {W}
lemma centered_slice (hw : W.Fixed) (k : Fin l → L) (F G : RawTest l)
    (h : ∀ p, (∑ t, p t) = 0 → F p = G p) :
    ⟪d.o.Ω,W.positions k F⟫_ℂ = ⟪d.o.Ω,W.positions k G⟫_ℂ := by
  rw [← push_expected,← push_expected]
  exact slice_eq hw k (fun _ _ => Eventually.of_forall fun q => h _ (zero_total q))

lemma exchange_transfer (p : Points l) (hz : ∑ k, p k = 0) :
    Multi.transfer n m (Lists.gaps n (D.pair p).1,Lists.gaps m (Fin.tail (D.pair p).2)) =
      (D.pair p).2 0 := by
  have h := (separateGaps_fst D p).trans hz
  exact (sub_eq_zero.mp h).symm

lemma between_three (hw : W.Fixed) (f : RawTest n) (h : Test) (g : RawTest m) :
    W.between D i a j (three f h g) =
    ⟪W.momentum i f,W.positions (Fin.cons a j) (Lists.pack m (tensor h (Lists.pull m g)))⟫_ℂ := by
  rw [TensorWightman.QFT.Wightman.System.momentum,ContinuousLinearMap.comp_apply,W.adjoint_kernel D]
  apply centered_slice hw
  intro p hp
  change insertCommon D (three f h g) p = _
  rw [insertCommon_apply,three_apply,exchange_transfer D p hp,hp,heat_zero,one_mul,glued_apply]
  change h ((D.pair p).2 0) * (conj (f _) * g _) =
    conj (f _) * (h ((D.pair p).2 0) * g _)
  exact mul_left_comm _ _ _

def edges (p : Points l) : Sides n m :=
  (Lists.gaps n (D.pair (positionsAtZero p)).1,Lists.gaps m (Fin.tail (D.pair (positionsAtZero p)).2))

lemma edges_cont : Continuous (edges D) :=
  ((((separateGaps D).continuous.comp (zero_cont _)).snd) : Continuous _)

lemma edges_causal {p : Points l} (hp : p ∈ causal l) :
    edges D p ∈ (causal n) ×ˢ (causal m) := by
  have h := D.carriers (zero_total p) (zero_carrier hp)
  exact ⟨h.1,Cut.tail_causal h.2⟩

lemma insert_zero (F : Multi.Joint n m) (p : Points l) :
    insertCommon D F (positionsAtZero p) = F (edges D p) := by
  rw [insertCommon_apply,show (∑ k, positionsAtZero p k) = 0 from zero_total p,heat_zero,one_mul]
  rfl

theorem between_eq (hw : W.Fixed) {F G : Multi.Joint n m}
    (he : ∀ x ∈ (causal n) ×ˢ (causal m), ⇑F =ᶠ[𝓝 x] ⇑G) :
    W.between D i a j F = W.between D i a j G := by
  let k := W.stitch D i (Fin.cons a j)
  change ⟪d.o.Ω,W.positions k (insertCommon D F)⟫_ℂ = ⟪d.o.Ω,W.positions k (insertCommon D G)⟫_ℂ
  rw [← push_expected,← push_expected]
  apply slice_eq hw
  intro p hp
  filter_upwards [(he _ (edges_causal D hp)).comp_tendsto ((edges_cont D).tendsto p)] with q h
  change insertCommon D F (positionsAtZero q) = insertCommon D G (positionsAtZero q)
  rw [insert_zero,insert_zero]
  exact h

lemma ready_zero {y : Points m} (hy : y ∈ positive m) : TensorWightman.QFT.Lists.Cut.ready (prepend 0 y) := by
  intro k
  cases k using Fin.cases with
  | zero => exact ⟨le_rfl,fun h => (h rfl).elim⟩
  | succ k => exact ⟨(hy k).le,fun _ => hy k⟩

def wickTest (x : Points n) := flip n (euclideanTest x)
def wickPair (x : Points n) (y : Points m) := tensor (sharp (wickTest x)) (wickTest y)

theorem between_value (hw : W.Fixed) {x : Points n} {y : Points m}
    (hx : x ∈ positive n) (hy : y ∈ positive m) :
    W.between D i a j (wickPair x y) =
      value (W.scalar (W.stitch D i (Fin.cons a j))) (D.fuse x (prepend 0 y)) := by
  let k := W.stitch D i (Fin.cons a j)
  let z := D.fuse x (prepend 0 y)
  change ⟪d.o.Ω,W.positions k (insertCommon D (wickPair x y))⟫_ℂ =
    ⟪d.o.Ω,W.positions k (positionTest z)⟫_ℂ
  rw [← push_expected,← push_expected]
  apply slice_eq hw
  intro p hp
  have h := zero_carrier hp
  have hc := D.carriers (zero_total p) h
  have ht := D.pair.continuous.comp (zero_cont l)
  have ht' : Continuous (fun q => Fin.tail (D.pair (positionsAtZero q)).2) :=
    continuous_pi fun k => (continuous_apply k.succ).comp ht.snd
  filter_upwards [(position_germ hx hc.1).comp_tendsto (ht.fst.tendsto p),
    (position_germ hy (Cut.tail_causal hc.2)).comp_tendsto (ht'.tendsto p),
    (position_germ (D.strict hx (ready_zero hy)) h).comp_tendsto ((zero_cont l).tendsto p)]
      with q h₁ h₂ h₃
  change insertCommon D (wickPair x y) (positionsAtZero q) = positionTest z (positionsAtZero q)
  rw [insert_zero]
  change conj (positionTest x (D.pair (positionsAtZero q)).1) *
    positionTest y (Fin.tail (D.pair (positionsAtZero q)).2) = _
  refine Eq.trans (congrArg₂ (· * ·) (congrArg (starRingEnd ℂ) h₁) h₂) (Eq.trans ?_ h₃.symm)
  simp only [comp_apply,← Complex.exp_conj,← Complex.exp_add]
  apply congrArg Complex.exp
  rw [D.reflection _ _ (positionsAtZero q) (zero_total q),Cut.energy_split (prepend 0 y)]
  simp only [prepend,Fin.cons_zero,Fin.tail_cons,Cut.zero_term,zero_add]

end SpinGap.Pilot.Wightman.System
