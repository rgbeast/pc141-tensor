module

public import LocalityLimit

@[expose] public section

/-! The canonical stress combination in all four signed branches.
The two derivative orders account for the two assignments of external lines. -/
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

def canonical (m : ℝ) (i j : Ix) (F : Option Ix → Option Ix → Symbol) : Symbol :=
  F (some i) (some j) + F (some j) (some i) +
    (↑(Polarization.metric i j) : ℂ) • ((↑m^2 : ℂ) • F none none -
      (F (some 0) (some 0) - F (some 1) (some 1) -
        F (some 2) (some 2) - F (some 3) (some 3)))

lemma canonical_valid {F : Option Ix → Option Ix → Symbol}
    (d : Domain u v w y) (h : ∀ a b, Valid m u v w y (F a b)) (i j : Ix) :
    Valid m u v w y (canonical m i j F) :=
  ((h _ _).add (h _ _) d).add
    ((((h _ _).scale _).sub ((((h _ _).sub (h _ _) d).sub (h _ _) d).sub (h _ _) d) d).scale _) d

lemma product_deriv (m : ℝ) (i j : Ix) (c : Branch) (z : Pair) :
    product m (some i) (some j) c z =
      -(↑(KL.lower (mom (shellPoint m c.1 z.1)) i) *
        ↑(KL.lower (mom (shellPoint m c.2 z.2)) j) : ℂ) := by
  rw [product,poly,poly,mul_mul_mul_comm,neg_mul_neg,Complex.I_mul_I,neg_one_mul]

lemma product_none (m : ℝ) (c : Branch) (z : Pair) :
    product m none none c z = 1 := one_mul _

lemma canonical_vertex (m : ℝ) (i j : Ix) :
    canonical m i j (product m) = vertex m i j := by
  have l₀ (k : Space3) : FreeScalar.line m k 0 = energy m k := rfl
  have l₁ (k : Space3) : FreeScalar.line m k 1 = k.1 := rfl
  have l₂ (k : Space3) : FreeScalar.line m k 2 = k.2.1 := rfl
  have l₃ (k : Space3) : FreeScalar.line m k 3 = k.2.2 := rfl
  funext c z
  rcases c with ⟨_|_,_|_⟩ <;>
    simp only [canonical,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,product_deriv,
      shellPoint,lower_point,lower_negative,vertex,FreeScalar.vertex,FreeScalar.product,crossing,
      product_none,Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_sub,
      Complex.ofReal_pow,dot] <;>
    simp only [l₀,l₁,l₂,l₃] <;>
    ring

lemma canonical_phase (m : ℝ) (i j : Ix) (x : H4) :
    canonical m i j (fun a b => phase m x (product m a b)) = phase m x (vertex m i j) := by
  rw [← canonical_vertex]
  funext c z
  simp only [canonical,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,phase]
  ring

end SpinGap.Pilot.Locality
