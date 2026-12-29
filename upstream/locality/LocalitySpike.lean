module

public import LocalityAlgebra

@[expose] public section

/-! Shrinking translated bumps and their derivatives realize the field
and its first derivatives in every signed Fourier branch. -/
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

def spike (x : H4) (n : ℕ) : Option Ix → SpaceTest
  | none => shiftTest x (center n)
  | some i => partialLast i (shiftTest x (center n))

def poly : Option Ix → H4 → ℂ
  | none => fun _ => 1
  | some i => fun q => -I * ↑(KL.lower (mom q) i)

lemma spike_response (x : H4) (n : ℕ) (p : H4) (a : Option Ix) :
    response p (spike x n a) = poly a p * wave x p * response p (center n) := by
  cases a with
  | none => rw [spike,response_shift,poly,one_mul]
  | some i =>
    rw [spike,response_partial,response_shift,poly]
    ring

lemma center_bound (p : H4) (n : ℕ) : ‖response p (center n)‖ ≤ 1 := by
  refine (response_bound _ _).trans_eq ?_
  rw [← (localBump n).integral_normed (μ := volume)]
  apply integral_congr_ae
  filter_upwards with x
  change ‖(↑((localBump n).normed volume x) : ℂ)‖ = _
  rw [Complex.norm_real,Real.norm_of_nonneg ((localBump n).nonneg_normed _)]

lemma lower_negative (m : ℝ) (k : Space3) (i : Ix) :
    KL.lower (mom (-point m k)) i = -FreeScalar.line m k i := by
  rw [map_neg,← lower_point]
  fin_cases i <;> simp [KL.lower]

lemma poly_growth (m : ℝ) (a : Option Ix) (s : Bool) :
    Growth (fun k => poly a (shellPoint m s k)) := by
  cases a with
  | none => exact Growth.const 1
  | some i =>
    cases s
    · simp only [poly,shellPoint,lower_negative,Complex.ofReal_neg]
      simpa only [neg_one_mul] using!
        (Growth.const (-I)).mul ((Growth.const (-1)).mul (line_growth m i))
    simp only [poly,shellPoint,lower_point]
    exact (Growth.const _).mul (line_growth m i)

def product (m : ℝ) (a b : Option Ix) (c : Branch) (z : Pair) :=
  poly a (shellPoint m c.1 z.1) * poly b (shellPoint m c.2 z.2)

def phase (m : ℝ) (x : H4) (P : Symbol) (c : Branch) (z : Pair) :=
  wave x (sumPoint m c z) * P c z

lemma product_bounded (m : ℝ) (a b : Option Ix) : Bounded (product m a b) :=
  fun c => outer_growth (poly_growth m a c.1) (poly_growth m b c.2)

lemma phase_bounded (m : ℝ) (x : H4) (h : Bounded P) : Bounded (phase m x P) := by
  intro c
  have hc : Growth (fun z => wave x (sumPoint m c z)) :=
    ⟨(wave_fixed _).comp (sumPoint_cont _ _),0,1,zero_le_one,fun _ => by rw [wave_norm,pow_zero,one_mul]⟩
  exact hc.mul (h c)

end SpinGap.Pilot.Locality
