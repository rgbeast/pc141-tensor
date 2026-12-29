module

public import ChargeProducts

@[expose] public section

/-! Pass from a local operator equation for a single component to the
commutator identity with arbitrary extra fields on both sides. -/
open MeasureTheory Set Filter Topology Function
open scoped Real InnerProductSpace
noncomputable section
namespace SpinGap.Pilot.ChargeBoundary
open Profile Tube Lists Modulation Wightman Wightman.System
open TensorWightman.QFT.Wightman.System (field smear)
open Corr (SpaceTest)
variable {n : ℕ} {X : Type}

lemma insert_cons (k : Fin (n+1)) (x : X) (g : Fin (n+1) → X) :
    Fin.insertNth (α := fun _ => X) k.succ x g =
      Fin.cons (g 0) (Fin.insertNth (α := fun _ => X) k x (Fin.tail g)) := by
  apply Fin.insertNth_eq_iff.mpr
  constructor
  · rw [Fin.cons_succ,Fin.insertNth_apply_same]
  · funext j
    cases j using Fin.cases with
    | zero => simp [Fin.removeNth]
    | succ i => simp [Fin.removeNth,Fin.tail]

lemma put_succ (i : Fin n) (before : Bool) (x : X) (g : Fin (n+1) → X) :
    put i.succ before x g = Fin.cons (g 0) (put i before x (Fin.tail g)) := by
  cases before
  · exact insert_cons i.succ x g
  · exact insert_cons i.castSucc x g

lemma put_first (x : X) (g : Fin (n+1) → X) :
    put 0 true x g = Fin.cons x g := Fin.insertNth_zero' _ _

lemma put_second (x : X) (g : Fin (n+1) → X) :
    put 0 false x g = Fin.cons (g 0) (Fin.cons x (Fin.tail g)) := by
  rw [put,show slot (0 : Fin (n+1)) false = (0 : Fin (n+1)).succ from rfl,
    insert_cons,Fin.insertNth_zero']

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {L : Type} [AddCommGroup L] [Module ℂ L] {d : Last.Data E} {F : System d L}

lemma commuted (a : Fin n → L) (i : Fin n) (T : L)
    (f : Fin n → SpaceTest) (b x y : SpaceTest)
    (h : ∀ v : F.domain, Complex.I •
       (F.field T b (F.field (a i) x v) - F.field (a i) x (F.field T b v)) =
        F.field (a i) y v) :
    Complex.I •
      (F.letters (put i true T a) (put i true b (update f i x)) -
       F.letters (put i false T a) (put i false b (update f i x))) =
      F.letters a (update f i y) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      rw [put_first,put_first,put_second,put_second]
      simp only [F.cons,Fin.cons_zero,Fin.tail_cons,update_self,Fin.tail_update_zero]
      exact h _
    | succ j =>
      have ht := ih (Fin.tail a) j (Fin.tail f) h
      rw [put_succ,put_succ,put_succ,put_succ]
      simp only [F.cons,Fin.cons_zero,Fin.tail_cons,Fin.tail_update_succ,
        update_of_ne (Fin.succ_ne_zero j).symm]
      simp only [F.cons] at ht
      rw [← map_sub,← _root_.map_smul,ht]

def matrix (F : System d L) (a : Fin n → L) (f : Fin n → SpaceTest) :=
  ⟪d.o.Ω,(F.letters a f : E)⟫_ℂ

/-- One fixed stress test in time-first coordinates. The field B is
tested on real smooth functions of compact support sufficiently close
to the origin. The operator and its time derivative use time last. -/
def LocalRule (F : System d L) (T B : L) (φ : SpaceTest) : Prop :=
  ∃ U ∈ 𝓝 (0 : H4), ∀ ψ : SpaceTest, HasCompactSupport ⇑ψ →
    (∀ v, (ψ v).im = 0) → tsupport ψ ⊆ U → ∀ v : F.domain,
    Complex.I • (F.field T (adapt φ) (F.field B (adapt ψ) v) -
      F.field B (adapt ψ) (F.field T (adapt φ) v)) =
      F.field B (-(partialLast 0 (adapt ψ))) v

/-- A scalar version using just the shrinking central tests. -/
def MatrixRule (F : System d L) (T : L) (a : Fin n → L) (i : Fin n) (φ : SpaceTest) : Prop :=
  ∀ f : Fin n → SpaceTest, ∀ᶠ k in atTop,
    Complex.I * (matrix F (put i true T a) (put i true (adapt φ) (update f i (adapt (center k)))) -
      matrix F (put i false T a) (put i false (adapt φ) (update f i (adapt (center k))))) =
      matrix F a (update f i (-(partialLast 0 (adapt (center k)))))

theorem LocalRule.matrix {a : Fin n → L} {i : Fin n} {T : L} {φ : SpaceTest}
    (h : LocalRule F T (a i) φ) : MatrixRule F T a i φ := by
  obtain ⟨U,hu,hc⟩ := h
  intro f
  filter_upwards [center_small hu] with k hk
  have he := commuted a i T f _ _ _ (hc _ (center_compact k) (center_real k) hk)
  have h' := congrArg (fun v : F.domain => ⟪d.o.Ω,(v : E)⟫_ℂ) he
  simpa only [matrix,Submodule.coe_smul_of_tower,Submodule.coe_sub,
    inner_smul_right,inner_sub_right] using! h'

lemma expected_matrix (F : System d L) (a : Fin n → L) (g : Fin n → Test) :
    F.expected a (elementary g) = matrix F a (smear ∘ g) := by
  change ⟪d.o.Ω,F.momentum a (elementary g)⟫_ℂ = _
  rw [F.on_elements]
  rfl

lemma smear_update (i : Fin n) (g : Fin n → Test) (ψ : SpaceTest) :
    smear ∘ update g i (Corr.forward ψ) = update (smear ∘ g) i (adapt ψ) := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [comp_apply,update_self,smear,ContinuousLinearMap.comp_apply,Corr.right]
  · rw [comp_apply,update_of_ne h,update_of_ne h]
    rfl

lemma smear_product (i : Fin n) (before : Bool) (φ ψ : SpaceTest) (g : Fin n → Test) :
    smear ∘ productTests i before φ ψ g =
      put i before (adapt φ) (update (smear ∘ g) i (adapt ψ)) := by
  rw [productTests,← smear_update]
  apply funext
  rw [Fin.forall_iff_succAbove (slot i before)]
  constructor
  · simp only [comp_apply,put_here,smear,ContinuousLinearMap.comp_apply,Corr.right]
  · intro k
    rw [comp_apply,put_other,put_other]
    rfl

lemma smear_velocity (i : Fin n) (ψ : SpaceTest) (g : Fin n → Test) :
    smear ∘ velocity i ψ g =
      update (smear ∘ g) i (-(partialLast 0 (adapt ψ))) := by
  rw [velocity,smear_update,map_neg,adapt_derivative]

theorem MatrixRule.products {a : Fin n → L} {i : Fin n} {T : L} {φ : SpaceTest}
    (h : MatrixRule F T a i φ) (g : Fin n → Test) :
    ∀ᶠ k in atTop, Complex.I *
      (F.expected (put i true T a) (elementary (productTests i true φ (center k) g)) -
       F.expected (put i false T a) (elementary (productTests i false φ (center k) g))) =
      F.expected a (elementary (velocity i (center k) g)) := by
  filter_upwards [h (smear ∘ g)] with k hk
  rw [expected_matrix,expected_matrix,expected_matrix,smear_product,smear_product,smear_velocity]
  exact hk

end SpinGap.Pilot.ChargeBoundary
