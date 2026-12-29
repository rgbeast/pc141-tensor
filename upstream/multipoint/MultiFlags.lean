module

public import MultiVacuumProduct

@[expose] public section

/-! Both independent vacuum flags on real product tests in the original common domain. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Wightman.System
open TensorWightman.QFT.Wightman.System (lower on_elements pin_apply smear vacuum_pin)
open TensorWightman.QFT.Wightman.System (sharp)
open Profile Tube Multi
open Modulation (Test)
open Lists (Cut)
open Tests (tensor tensorRight tensorLeft atSlice)
open Schwartz (S)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : System d L} {n m l : ℕ}

variable (W : System d L) (i : Fin n → L) (a : L) (j : Fin m → L)

def starExpected : Dist n where
  toFun f := conj (W.expected i (sharp f))
  map_add' := by intro x y; simp
  map_smul' := by intro c x; simp [map_smulₛₗ]
  cont := (W.expected i).continuous.comp sharp.continuous |>.star

def flagged : Bool → Bool → Multi.Kernel n m
  | false,false => W.bare i a j
  | true,false => fromLeft (W.starExpected i) (W.bare (n := 0) 0 a j)
  | false,true => fromRight (W.expected j) (W.bare (m := 0) i a 0)
  | true,true => fromLeft (W.starExpected i) (fromRight (W.expected j)
      (W.bare (n := 0) (m := 0) 0 a 0))

def lettersAt (f : Fin n → Test) := W.letters i (smear ∘ f)
def project (b : Bool) (u : W.domain) : W.domain :=
  if b then ⟪d.o.Ω,(u:E)⟫_ℂ • W.Ω else u

lemma project_coe (b : Bool) (u : W.domain) :
    (W.project b u : E) = Vacuum.State.slot d.o b u := by
  cases b <;> rfl

variable {W}

lemma expected_pinned (hw : W.Fixed) : pinned (W.expected i) := by
  intro f g h
  cases n with
  | zero => exact congrArg _ (SchwartzMap.ext (fun p => h p (total_zero _)))
  | succ n =>
    rw [vacuum_pin hw i f,vacuum_pin hw i g]
    apply congrArg
    apply SchwartzMap.ext
    intro p
    rw [pin_apply,pin_apply,h _ (by rw [total_first]; rfl)]

lemma star_pinned (hw : W.Fixed) : pinned (W.starExpected i) :=
  fun f g h => congrArg (starRingEnd ℂ)
    (expected_pinned i hw (sharp f) (sharp g) fun p hp => congrArg (starRingEnd ℂ) (h p hp))

lemma star_on_sharp (W : System d L) (f : RawTest n) :
    W.starExpected i (sharp f) = conj (W.expected i f) := by
  change conj (W.expected i (sharp (sharp f))) = _
  rw [sharp_sharp]

lemma bare_elements (hw : W.Fixed) (f : Fin n → Test) (h : Test) (g : Fin m → Test) :
    W.bare i a j (three (Lists.elementary f) h (Lists.elementary g)) =
      ⟪(W.lettersAt i f : E),(W.field a (smear h) (W.lettersAt j g) : E)⟫_ℂ := by
  rw [bare,between_three _ _ _ _ hw,on_elements,Lists.elementary,Lists.pull_push,
    ← Lists.simple_cons,W.product,W.cons]
  simp only [Fin.cons_zero,Fin.tail_cons,comp_apply]
  rfl

lemma one_element : Lists.one = Lists.elementary (0 : Fin 0 → Test) := by
  apply SchwartzMap.ext
  intro x
  rfl

lemma no_letters (W : System d L) : W.lettersAt (n := 0) 0 0 = W.Ω := W.empty_letters _ _

lemma expected_element (W : System d L) (f : Fin n → Test) :
    W.expected i (Lists.elementary f) = ⟪d.o.Ω,(W.lettersAt i f : E)⟫_ℂ :=
  congrArg (fun u => ⟪d.o.Ω,u⟫_ℂ) (W.on_elements i f)

lemma flagged_elements (hw : W.Fixed) (b c : Bool)
    (f : Fin n → Test) (h : Test) (g : Fin m → Test) :
    W.flagged i a j b c (three (Lists.elementary f) h (Lists.elementary g)) =
      ⟪(W.project b (W.lettersAt i f) : E),
        (W.field a (smear h) (W.project c (W.lettersAt j g)) : E)⟫_ℂ := by
  cases b <;> cases c
  · exact bare_elements i a j hw f h g
  · rw [flagged,fromRight_three (expected_pinned j hw),one_element,bare_elements _ _ _ hw,
      no_letters,expected_element]
    simp only [project,Bool.false_eq_true,ite_false,ite_true,_root_.map_smul,
      Submodule.coe_smul_of_tower,inner_smul_right]
    exact mul_comm _ _
  · rw [flagged,fromLeft_three (star_pinned i hw),one_element,bare_elements _ _ _ hw,
      no_letters,star_on_sharp,expected_element]
    simp only [project,Bool.false_eq_true,ite_false,ite_true,Submodule.coe_smul_of_tower,inner_smul_left]
  · rw [flagged,fromLeft_three (star_pinned i hw),fromRight_three (expected_pinned j hw),
      one_element,bare_elements _ _ _ hw,no_letters,star_on_sharp,expected_element,expected_element]
    simp only [project,ite_true,_root_.map_smul,Submodule.coe_smul_of_tower,inner_smul_left,
      inner_smul_right]
    ring

lemma star_on_wick (W : System d L) (x : Points n) :
    W.starExpected i (sharp (wickTest x)) = conj (value (W.scalar i) x) :=
  W.star_on_sharp i _

lemma wick_empty (x : Points 0) : wickTest x = Lists.one := by
  apply SchwartzMap.ext
  intro p
  have hp : lower 0 p ∈ Cone.cone 0 := causal_sub _ (fun k => Fin.elim0 k)
  have hx : x ∈ positive 0 := fun k => Fin.elim0 k
  change euclideanTest x (lower 0 p) = 1
  rw [euclideanTest,(Residual.packet_near (Cone.damping hx) hp).eq_of_nhds,
    Subsingleton.elim (lower 0 p) 0,map_zero,Complex.exp_zero]

lemma sharp_one : sharp Lists.one = Lists.one := by
  apply SchwartzMap.ext
  intro q
  rw [sharp_apply,one_zero,map_one]

end SpinGap.Pilot.Wightman.System
