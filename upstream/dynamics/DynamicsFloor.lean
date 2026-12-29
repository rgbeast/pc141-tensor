module

public import DynamicsPhase

@[expose] public section

/-! The reverse triangle inequality, including the empty sector.
The invariant mass of n positive shell momenta is at least n times the mass. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Dynamics
open Profile Last Last.Bochner
open Shell Fock Reconstruction
open Corr (SpaceTest)
open Flux (Ix)
variable {n : ℕ} {u v : Fock.State} {A B : Fock.Kernel} {m : ℝ}
    {f g : SpaceTest} {c : Label} {l r : Words Label}

open Wightman.FieldsOn
def total (m : ℝ) (n : ℕ) (z : Tuple n) := momentum m (List.ofFn z)

lemma total_cont (m : ℝ) (n : ℕ) : Continuous (total m n) := by
  induction n with
  | zero =>
    have h : total m 0 = fun _ => (0 : H4) := by funext z; simp [total,momentum]
    rw [h]
    exact continuous_const
  | succ n ih =>
    have e : total m (n+1) = fun z => point m (z 0) + total m n (fun i => z i.succ) := by
      funext z
      rw [total,List.ofFn_succ,momentum_cons]
      rfl
    rw [e]
    exact ((point_cont m).comp (continuous_apply 0)).add
      (ih.comp (continuous_pi (fun i => continuous_apply i.succ)))

lemma add_floor {p q : H4} {a b : ℝ}
    (hp : 0 ≤ p 3) (hq : 0 ≤ q 3) (ha : a^2 ≤ Last.square p) (hb : b^2 ≤ Last.square q) :
    (a+b)^2 ≤ Last.square (p+q) := by
  unfold Last.square at *
  have he : spatial (p+q) = spatial p + spatial q := by
    ext i
    fin_cases i <;> rfl
  have he' : (p+q) 3 = p 3 + q 3 := rfl
  rw [he,he']
  let x := ‖spatial p‖
  let y := ‖spatial q‖
  have h₁ : x^2+a^2 ≤ (p 3)^2 := by dsimp [x]; linarith
  have h₂ : y^2+b^2 ≤ (q 3)^2 := by dsimp [y]; linarith
  have h₃ : (x*y+a*b)^2 ≤ (p 3*q 3)^2 := by
    rw [mul_pow]
    apply le_trans _ (mul_le_mul h₁ h₂ (by positivity) (by positivity))
    nlinarith [_root_.sq_nonneg (a*y-b*x)]
  have h₄ : x*y+a*b ≤ p 3*q 3 := by nlinarith [mul_nonneg hp hq]
  have h₅ : ‖spatial p + spatial q‖^2 ≤ (x+y)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
  nlinarith

lemma mass_floor (hm : 0 < m) (l : Fock.Momenta) :
    (l.length : ℝ)*m ≤ momentum m l 3 ∧
    ((l.length : ℝ)*m)^2 ≤ Last.square (momentum m l) := by
  induction l with
  | nil => simp [momentum,Last.square,magnitude]
  | cons k l ih =>
    rw [momentum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ m]
    have he := FreeScalar.energy_floor m k
    refine ⟨add_le_add he ih.1,add_floor (hm.le.trans he) (le_trans (by positivity) ih.1)
      (square_point m k).ge ih.2⟩

lemma total_bounds (hm : 0 < m) (z : Tuple n) :
    (n:ℝ)*m ≤ total m n z 3 ∧ ((n:ℝ)*m)^2 ≤ Last.square (total m n z) := by
  simpa only [List.length_ofFn,total] using! mass_floor hm (List.ofFn z)

lemma total_future (hm : 0 < m) (z : Tuple n) : total m n z ∈ futureSet :=
  (mem_future _).mpr ⟨le_trans (by positivity) (total_bounds hm z).1,
    le_trans (by positivity) (total_bounds hm z).2⟩

lemma nonempty_floor (hm : 0 < m) (z : Tuple (n+1)) :
    m ≤ total m (n+1) z 3 ∧ m^2 ≤ Last.square (total m (n+1) z) := by
  have he : m ≤ ((n+1:ℕ):ℝ)*m := by push_cast; nlinarith [(show 0 ≤ (n:ℝ)*m by positivity)]
  exact ⟨he.trans (total_bounds hm z).1,
    (pow_le_pow_left₀ hm.le he 2).trans (total_bounds hm z).2⟩

@[simp] lemma total_nil (m : ℝ) (z : Tuple 0) : total m 0 z = 0 := by simp [total,momentum]

end SpinGap.Pilot.Dynamics
