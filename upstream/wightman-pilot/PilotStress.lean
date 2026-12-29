module

public import PilotEuclidean

@[expose] public section

/-! The 02/12 block inside the full rank-two field. -/

open Set Filter Topology Matrix
open scoped Real ComplexConjugate Matrix
noncomputable section
namespace SpinGap.Pilot.Stress
open Profile Pairing
open Tube (RawTest positive Points)
open Tensor (I2 Block)
open Fields (Index Args weight polar)

def rank : Unit → ℕ := fun _ => 2
abbrev Kernel := Pair.Kernel (Index rank)
abbrev Coeff := I2 → ℂ
def embed (a : Coeff) : Pol.Vec := ![a 0,a 1,0,0]
def arg (a : Coeff) : Args rank := ⟨(),![embed a,Fields.unitVec 2]⟩
def un (i : I2) : Coeff := fun j => if j = i then 1 else 0
def comp (i : I2) : Args rank := arg (un i)
def idx (i : I2) : Index rank := ⟨(),![![0,2],![1,2]] i⟩

lemma comp_basis (i : I2) : comp i = Fields.basis (idx i) := by
  unfold comp arg Fields.basis idx
  congr 1
  funext k l
  change Fin 2 at k
  fin_cases i <;> fin_cases k <;> fin_cases l <;>
    simp [embed,un,Fields.unitVec]

def Linear (g : Pol.Vec → Pol.Vec) : Prop := ∀ (a b : ℂ) (u v : Pol.Vec),
    g (a • u + b • v) = a • g u + b • g v

lemma linWick : Linear Pol.wick := by
  intro a b u v
  funext k
  simp only [Pol.wick,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma linLor (d : Axis) (z : ℂ) : Linear (Pol.lor d z) := by
  intro a b u v
  funext k
  simp only [Pol.lor,Pol.changePlane,Pol.proj_add,Pol.proj_smul,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul]
  ring

lemma Linear.comp {g f : Pol.Vec → Pol.Vec} (hg : Linear g) (hf : Linear f) :
    Linear (g ∘ f) := by
  intro a b u v
  simp only [Function.comp_apply,hf a b,hg a b]

def flip (W : Kernel) : Kernel := fun i j => W j i

lemma flip_polar (W : Kernel) (i j : Args rank) (f : RawTest 1) :
    polar (flip W) i j f = polar W j i f := by
  rw [Fields.polar_apply,Fields.polar_apply,Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [mul_comm (Fields.weight i _)]
  rfl

/-- Each branch is a linear change of the original polarizations
followed by evaluation on a single Schwartz test. -/
lemma branch (W : Kernel) (v : Space3) (z : ℂ) :
    ∃ (U : Kernel) (g : Pol.Vec → Pol.Vec) (f : RawTest 1), Linear g ∧
      ∀ i j, Fields.S W v z i j = polar U (Fields.act g i) (Fields.act g j) f := by
  simp only [Fields.S,Pair.continued]
  split_ifs with h k
  · simp only [Pair.north,Fields.wick]
    refine ⟨W,Pol.wick,Residual.packet (Cone.cone 1) (Tensor.tubeForm v z),linWick,?_⟩
    intro i j
    exact congrArg (polar W (Fields.act Pol.wick i) (Fields.act Pol.wick j)) rfl
  · simp only [Pair.north,Fields.wick]
    refine ⟨flip W,Pol.wick,Residual.packet (Cone.cone 1) (Tensor.tubeForm (-v) (-z)),
      linWick,fun i j => ?_⟩
    rw [flip_polar]
  · let d := Pair.radial v
    let x := Tensor.longitudinal d v
    let u := Tensor.transverse d v
    simp only [Pair.patch]
    by_cases hx : 0 < x
    · simp only [ite_eq_left (show 0 < Tensor.longitudinal (Pair.radial v) v from hx)]
      refine ⟨W,_,Residual.packet (causal 1) (Tensor.stripe d u x (-z)),
        (linLor d (-((↑(π/2 : ℝ):ℂ) * Complex.I))).comp linWick,fun i j => ?_⟩
      rw [Pair.rotated]
      apply congrArg (polar W _ _)
      rfl
    · simp only [ite_eq_right (show ¬0 < Tensor.longitudinal (Pair.radial v) v from hx)]
      refine ⟨W,_,Residual.packet (causal 1) (Tensor.stripe d u (-x) z),
        (linLor d (-((↑(-(π/2) : ℝ):ℂ) * Complex.I))).comp linWick,fun i j => ?_⟩
      rw [Pair.rotated]
      apply congrArg (polar W _ _)
      rfl

lemma split_embed (a : Coeff) :
    embed a = a 0 • embed (un 0) + a 1 • embed (un 1) := by
  funext i
  fin_cases i <;> simp [embed,un]

lemma sum_weight {g : Pol.Vec → Pol.Vec} (hg : Linear g)
    (a : Coeff) (m : Fin 2 → Fin 4) :
    Fields.weight (Fields.act g (arg a)) m =
    a 0 * Fields.weight (Fields.act g (comp 0)) m +
    a 1 * Fields.weight (Fields.act g (comp 1)) m := by
  have he (a : Coeff) : Fields.weight (Fields.act g (arg a)) m =
      g (embed a) (m 0) * g (Fields.unitVec 2) (m 1) :=
    Fin.prod_univ_two (fun k : Fin 2 => g (![embed a,Fields.unitVec 2] k) (m k))
  rw [comp,comp,he,he,he,split_embed a,hg]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

def matrix (B : Args rank → Args rank → ℂ) : Block :=
  Matrix.of (fun i j => B (comp i) (comp j))

lemma polar_act (W : Kernel) {g : Pol.Vec → Pol.Vec} (hg : Linear g) (f : RawTest 1)
    (M : Block) (i j : I2) :
    polar W (Fields.act g (arg (M i))) (Fields.act g (arg (M j))) f =
    Tensor.act M (matrix (fun u v => polar W (Fields.act g u) (Fields.act g v) f)) i j := by
  simp only [Tensor.act,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_two,
    matrix,Matrix.of_apply,Fields.polar_apply]
  simp only [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  erw [sum_weight hg (M i) a,sum_weight hg (M j) b]
  ring

/-- The 02 and 12 components in the Euclidean section. -/
def block (W : Kernel) (q : Four) : Block := matrix (Fields.euclid W q)
def raw (W : Kernel) (q : Four) : Block :=
  Matrix.of (fun i j => value (W (idx i) (idx j)) (Pair.single q))

lemma acted (W : Kernel) (q : Four) (M : Block) (i j : I2) :
    Fields.euclid W q (arg (M i)) (arg (M j)) = Tensor.act M (block W q) i j := by
  obtain ⟨U,g,f,hg,he⟩ := branch W q.2 q.1
  have hh : Fields.euclid W q =
      fun u v => polar U (Fields.act g u) (Fields.act g v) f := funext fun u => funext (he u)
  rw [block,hh]
  exact polar_act U hg f M i j

lemma wick_comp (i : I2) : Fields.wick (comp i) = arg (Tensor.wick i) := by
  unfold Fields.wick Fields.act comp arg
  congr 1
  funext k l
  change Fin 2 at k
  fin_cases i <;> fin_cases k <;> fin_cases l <;>
    simp [embed,un,Fields.unitVec,Pol.wick,Pol.E0,Tensor.wick]

lemma turn_comp (θ : ℝ) (i : I2) :
    Fields.turn alongX θ (comp i) = arg (Tensor.rotation θ i) := by
  unfold Fields.turn Fields.act comp arg
  congr 1
  funext k l
  change Fin 2 at k
  fin_cases i <;> fin_cases k <;> fin_cases l <;>
    simp [embed,un,Fields.unitVec,Pol.turn,Pol.changePlane,Pol.proj,Pol.E,Pol.E0,
      alongX,Tensor.rotation]

variable {W : Kernel} {q : Four}

/-- Original ordered value, before changes of axes. This does not
use boost covariance or the spacelike exchange law. -/
theorem ordered (W : Kernel) (hp : 0 < q.1) :
    block W q = Tensor.act Tensor.wick (raw W q) := by
  let f := euclideanTest (Pair.single q)
  have hi (i : Args rank) : Fields.act id i = i := by cases i; rfl
  have he : raw W q = matrix (fun i j => polar W (Fields.act id i) (Fields.act id j) f) := by
    ext i j
    simp only [raw,matrix,Matrix.of_apply,hi,comp_basis,Fields.basis_polar,value,f]
  rw [he]
  ext i j
  have hd : Linear id := fun _ _ _ _ => rfl
  have eh := Pair.E_time (polar W) Fields.boost hp (Fields.wick (comp i)) (Fields.wick (comp j))
  rw [block,matrix,Matrix.of_apply,← polar_act W hd f Tensor.wick,hi,hi]
  rw [wick_comp,wick_comp] at eh
  simp only [Fields.euclid,Fields.S,wick_comp,f]
  exact eh

theorem rotate (h : Fields.Inputs W) (hq : q ≠ 0) (θ : ℝ) :
    block W (Pair.rotate alongX θ q) = Tensor.act (Tensor.rotation θ) (block W q) := by
  ext i j
  rw [block,matrix,Matrix.of_apply,h.rotate alongX θ hq,turn_comp,turn_comp]
  exact acted W q (Tensor.rotation θ) i j

theorem quarter (h : Fields.Inputs W) (hq : q ≠ 0) :
    block W (Pair.rotate alongX (π/2) q) =
      !![block W q 1 1, -block W q 1 0; -block W q 0 1, block W q 0 0] := by
  rw [rotate h hq,Tensor.rotation_quarter,Tensor.entries]

theorem exchange (h : Fields.Inputs W) (hq : q ≠ 0) : block W q = (block W (-q))ᵀ := by
  ext i j
  exact h.interchange hq (comp i) (comp j)

theorem gram (W : Kernel) (hp : 0 < q.1) :
    Tensor.timeSign * block W q = Tensor.wickᴴ * raw W q * Tensor.wick := by
  rw [ordered W hp,Tensor.reflected_gram]

theorem reflected_quarter (h : Fields.Inputs W) (hq : q ≠ 0) :
    Tensor.timeSign * block W (Pair.rotate alongX (π/2) q) =
      Tensor.act Tensor.J (Tensor.spaceSign * block W q) := by
  rw [rotate h hq,Tensor.rotation_quarter,Tensor.reflected_turn]

end SpinGap.Pilot.Stress
