module

public import LocalitySpike

@[expose] public section

/-! Removing the mollifier by dominated convergence in the two external
momenta. The two state arguments are held fixed throughout. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Locality
open Profile Last Last.Bochner
open Shell Fock Reconstruction
open Corr (SpaceTest)
open Flux (Ix)
open Complex (I)
open Pairing (dot)
open FreeScalar (energy)
open FreeScalar (Pair)
variable {K : Pair → ℂ} {A : Fock.Kernel}
variable {m : ℝ} {i j : Ix} {k p : Space3} {x : H4} {n : ℕ}
open Wightman Causal
variable {u v : Fock.State} {α β : Space3 → ℂ} {f g : SpaceTest} {l : Fock.Momenta}
open Reeh (response response_apply response_bound response_continuous response_shift)
variable {B C : Pair → ℂ}
variable {c : Bool × Bool} {w y : Fock.State} {P Q : (Bool × Bool) → Pair → ℂ}
open ChargeBoundary (center center_small center_compact localBump)
variable {a b : Option Ix}

def cutoff (m : ℝ) (n : ℕ) (c : Branch) (z : Pair) :=
  response (shellPoint m c.1 z.1) (center n) *
    response (shellPoint m c.2 z.2) (center n)

lemma cutoff_bound (m : ℝ) (n : ℕ) (c : Branch) (z : Pair) :
    ‖cutoff m n c z‖ ≤ 1 := by
  rw [cutoff,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (center_bound _ _)).trans (center_bound _ _)

lemma cutoff_cont (m : ℝ) (n : ℕ) (c : Branch) : Continuous (cutoff m n c) :=
  ((response_continuous _).comp ((shellPoint_cont _ _).comp continuous_fst)).mul
    ((response_continuous _).comp ((shellPoint_cont _ _).comp continuous_snd))

lemma cutoff_limit (m : ℝ) (c : Branch) (z : Pair) :
    Tendsto (fun n => cutoff m n c z) atTop (𝓝 1) := by
  simpa only [cutoff,one_mul] using! (Reeh.response_center (shellPoint m c.1 z.1)).mul
    (Reeh.response_center (shellPoint m c.2 z.2))

lemma cutoff_symbol (m : ℝ) (n : ℕ) (a b : Option Ix) (x : H4) (c : Branch) (z : Pair) :
    factor m (spike x n a) (spike x n b) c z =
      phase m x (product m a b) c z * cutoff m n c z := by
  simp only [factor,spike_response,phase,product,sumPoint,Dynamics.wave_sum,cutoff]
  ring

lemma weigh_limit (m : ℝ) (c : Branch) (hB : Rapid B) (hK : Growth K) :
    Tendsto (fun n => weigh m B (fun z => K z * cutoff m n c z)) atTop (𝓝 (weigh m B K)) := by
  unfold weigh
  apply tendsto_integral_filter_of_dominated_convergence _ _ _ ((hB.times hK).integrable (pairs m)).norm
  · filter_upwards with z
    simpa only [mul_one] using! (tendsto_const_nhds (x := B z)).mul
      ((tendsto_const_nhds (x := K z)).mul (cutoff_limit m c z))
  · exact Eventually.of_forall fun n =>
      (hB.cont.mul (hK.cont.mul (cutoff_cont m n c))).aestronglyMeasurable
  exact Eventually.of_forall fun n => ae_of_all _ fun z => by
    rw [← mul_assoc,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (cutoff_bound _ _ _ _)

theorem normal_limit (m : ℝ) (a b : Option Ix) (x : H4) (hu : Good u) (hv : Good v) :
    Tendsto (fun n => bracket m u (normal m (spike x n a) (spike x n b) v)) atTop
      (𝓝 (evaluate m u v (phase m x (product m a b)))) := by
  simp only [normal_symbol m _ _ hu hv,evaluate]
  apply tendsto_finsetSum
  intro c _
  have h := weigh_limit m c (weight_rapid m hu hv c)
    (phase_bounded m x (product_bounded m a b) c)
  simpa only [weigh,cutoff_symbol] using! h

end SpinGap.Pilot.Locality
