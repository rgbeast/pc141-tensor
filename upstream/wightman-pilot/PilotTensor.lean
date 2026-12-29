module

public import PilotRotation

@[expose] public section

/-! Wick continuation of finite multiplets, specialized to the stress
block (T_02,T_12). Matrices act on covariant indices. The second
index is transposed without complex conjugation in the holomorphic law. -/
open Set Filter Topology Matrix
open scoped Real Matrix ComplexConjugate
noncomputable section
namespace SpinGap.Pilot
open Tube
variable {n : ℕ}

/-- No analytic assumption on W. D is the known action on tensor
indices, not the distribution or its analytic extension. -/
theorem multiplet {ι : Type} [Fintype ι] (d : Axis) (W : ι → Dist n)
    (hs : ∀ i, Carriers.OnCompact (causal n) (W i))
    (D : ℂ → ι → ι → ℂ) (hd : ∀ i j, Differentiable ℂ (fun z => D z i j))
    (hb : ∀ (a : ℝ) (f : RawTest n) i,
      W i (pull (d.lift n a) f) = ∑ j, D a i j * W j f)
    {y : Points n} {θ : ℝ} (hy : y ∈ positive n) (hθ : |θ| < π)
    (hr : d.rotate y θ ∈ positive n) (i : ι) :
    value (W i) (d.rotate y θ) = ∑ j, D (θ * Complex.I) i j * value (W j) y := by
  have hg : Differentiable ℂ (fun z => ∑ j, D z i j * value (W j) y) :=
    Differentiable.fun_sum (fun j _ => (hd i j).mul (differentiable_const _))
  exact d.rotate_value (hs i) hy hθ hr hg (fun a => hb a _ i)

namespace Tensor
abbrev I2 := Fin 2
abbrev Block := Matrix I2 I2 ℂ
def act (M K : Block) : Block := M * K * Mᵀ
def realBoost (a : ℝ) : Block :=
  !![↑(Real.cosh a),-↑(Real.sinh a);-↑(Real.sinh a),↑(Real.cosh a)]
def complexBoost (z : ℂ) : Block :=
  !![Complex.cosh z,-Complex.sinh z;-Complex.sinh z,Complex.cosh z]
def wick : Block := !![Complex.I,0;0,1]
def rotation (θ : ℝ) : Block :=
  !![↑(Real.cos θ),↑(Real.sin θ);-↑(Real.sin θ),↑(Real.cos θ)]
def J : Block := !![0,1;-1,0]
def timeSign : Block := !![-1,0;0,1]
def spaceSign : Block := !![1,0;0,-1]

lemma act_comp (A B K : Block) : act A (act B K) = act (A * B) K := by
  simp only [act,transpose_mul,Matrix.mul_assoc]

lemma act_one (K : Block) : act 1 K = K := by simp [act]
lemma act_neg (A K : Block) : act (-A) K = act A K := by
  simp only [act,transpose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg]

lemma boost_real (a : ℝ) : complexBoost a = realBoost a := by
  simp [complexBoost,realBoost]

/-- Lower time indices acquire a factor i. This is where the Euclidean
rotation and its sign are fixed from the Lorentz transformation. -/
lemma wick_boost (θ : ℝ) : wick * complexBoost (θ * Complex.I) = rotation θ * wick := by
  simp only [wick,complexBoost,rotation,Matrix.mul_fin_two,Complex.cosh_mul_I,
    Complex.sinh_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_left_comm Complex.I,mul_comm]
  rw [← mul_assoc,Complex.I_mul_I,neg_one_mul,neg_neg]

lemma boost_diff (i j : I2) : Differentiable ℂ (fun z => complexBoost z i j) := by
  fin_cases i <;> fin_cases j
  · exact Complex.differentiable_cosh
  · exact Complex.differentiable_sinh.neg
  · exact Complex.differentiable_sinh.neg
  · exact Complex.differentiable_cosh

lemma act_diff (K : Block) (i j : I2) :
    Differentiable ℂ (fun z => act (complexBoost z) K i j) := by
  simp only [act,Matrix.mul_apply,transpose_apply]
  apply Differentiable.fun_sum
  intro k _
  exact Differentiable.mul (Differentiable.fun_sum
    (fun l _ => (boost_diff i l).mul (differentiable_const (K l k)))) (boost_diff j k)

abbrev PairDist (n : ℕ) := I2 → I2 → Dist n
def read (W : PairDist n) (f : RawTest n) : Block := fun i j => W i j f

/-- The only field inputs for the rotation. The first is spectral
support in all gaps. The second concerns only real Lorentz boosts. -/
structure RealData (d : Axis) (W : PairDist n) : Prop where
  support : ∀ i j, Carriers.OnCompact (causal n) (W i j)
  boost : ∀ (a : ℝ) (f : RawTest n),
    read W (pull (d.lift n a) f) = act (realBoost a) (read W f)

def raw (W : PairDist n) (y : Points n) : Block := read W (euclideanTest y)
def schwinger (W : PairDist n) (y : Points n) : Block := act wick (raw W y)

variable {d : Axis} {W : PairDist n}

/-- Real data determine the full two-index block after continuation. -/
theorem RealData.rotated_raw (h : RealData d W) {y : Points n} {θ : ℝ}
    (hy : y ∈ positive n) (hθ : |θ| < π) (hr : d.rotate y θ ∈ positive n) :
    raw W (d.rotate y θ) = act (complexBoost (θ * Complex.I)) (raw W y) := by
  apply Matrix.ext
  intro i j
  apply d.rotate_value (h.support i j) hy hθ hr (act_diff (raw W y) i j)
  intro a
  rw [boost_real,raw,← h.boost]
  rfl

theorem RealData.rotated (h : RealData d W) {y : Points n} {θ : ℝ}
    (hy : y ∈ positive n) (hθ : |θ| < π) (hr : d.rotate y θ ∈ positive n) :
    schwinger W (d.rotate y θ) = act (rotation θ) (schwinger W y) := by
  rw [schwinger,h.rotated_raw hy hθ hr,act_comp,wick_boost,← act_comp]
  rfl
lemma rotation_quarter : rotation (π / 2) = J := by
  simp [rotation,J]
lemma rotation_neg_quarter : rotation (-(π / 2)) = -J := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotation,J]

lemma J_square : J * J = -(1 : Block) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J,Matrix.one_fin_two]

lemma twice (K : Block) : act J (act J K) = K := by
  rw [act_comp,J_square,act_neg,act_one]

lemma J_transpose : Jᵀ = -J := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J]

lemma swap_time : timeSign * J = J * spaceSign := by
  simp [timeSign,spaceSign,J]
lemma swap_space : spaceSign * J = J * timeSign := by
  simp [timeSign,spaceSign,J]

lemma wick_sign : timeSign * wick = wickᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [timeSign,wick]

lemma wick_transpose : wickᵀ = wick := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The sign on the reflected first insertion makes the two Wick
factors conjugates. It would be incorrect to conjugate both labels in
the holomorphic boost continuation. -/
lemma reflected_gram (K : Block) :
    timeSign * act wick K = wickᴴ * K * wick := by
  rw [act,wick_transpose,← Matrix.mul_assoc,← Matrix.mul_assoc,wick_sign]

/-- A quarter turn swaps the two normal-index rules. -/
lemma reflected_turn (K : Block) : timeSign * act J K = act J (spaceSign * K) := by
  unfold act
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,swap_time,Matrix.mul_assoc J spaceSign]

lemma entries (K : Block) :
    act J K = !![K 1 1,-K 1 0;-K 0 1,K 0 0] := by
  ext i j
  simp only [act,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [J]

def thetaT (v : I2 → ℂ) : I2 → ℂ := timeSign *ᵥ (fun i => conj (v i))
def thetaX (v : I2 → ℂ) : I2 → ℂ := spaceSign *ᵥ (fun i => conj (v i))

lemma thetaT_coeff (v : I2 → ℂ) : thetaT v = ![-conj (v 0),conj (v 1)] := by
  ext i
  fin_cases i <;> simp [thetaT,timeSign,mulVec,dotProduct,Fin.sum_univ_two]
lemma thetaX_coeff (v : I2 → ℂ) : thetaX v = ![conj (v 0),-conj (v 1)] := by
  ext i
  fin_cases i <;> simp [thetaX,spaceSign,mulVec,dotProduct,Fin.sum_univ_two]
lemma J_coeff (v : I2 → ℂ) : J *ᵥ v = ![v 1,-v 0] := by
  ext i
  fin_cases i <;> simp [J,mulVec,dotProduct,Fin.sum_univ_two]

theorem reflection_laws (v : I2 → ℂ) :
    thetaT (thetaT v) = v ∧ thetaX (thetaX v) = v ∧
    thetaT (thetaX v) = thetaX (thetaT v) ∧
    thetaT (J *ᵥ v) = J *ᵥ thetaX v ∧ thetaX (J *ᵥ v) = J *ᵥ thetaT v := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ext i <;> fin_cases i <;>
    simp [thetaT_coeff,thetaX_coeff,J_coeff]

end Tensor
end SpinGap.Pilot
