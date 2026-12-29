module

public import LocalityTensor

@[expose] public section

/-! Linear operations on the class of symbols whose two matrix
elements agree. This will implement trace subtraction at a point. -/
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

def Agrees (m : ℝ) (u v w y : Fock.State) (P : Symbol) :=
  evaluate m u v P = evaluate m w y P

def Valid (m : ℝ) (u v w y : Fock.State) (P : Symbol) :=
  Bounded P ∧ Agrees m u v w y P

lemma evaluate_add (m : ℝ) (hu : Good u) (hv : Good v) (h : Bounded P) (k : Bounded Q) :
    evaluate m u v (P+Q) = evaluate m u v P + evaluate m u v Q := by
  rw [evaluate,evaluate,evaluate,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => weigh_add _ (weight_rapid _ hu hv c) (h c) (k c)

lemma evaluate_sub (m : ℝ) (hu : Good u) (hv : Good v) (h : Bounded P) (k : Bounded Q) :
    evaluate m u v (P-Q) = evaluate m u v P - evaluate m u v Q := by
  rw [evaluate,evaluate,evaluate,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun c _ => weigh_sub _ (weight_rapid _ hu hv c) (h c) (k c)

lemma evaluate_scale (m : ℝ) (u v : Fock.State) (P : Symbol) (a : ℂ) :
    evaluate m u v (a • P) = a * evaluate m u v P := by
  rw [evaluate,evaluate,Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => weigh_scale _ _ _ _

structure Domain (u v w y : Fock.State) : Prop where
  left : Good u
  right : Good v
  left' : Good w
  right' : Good y

lemma Valid.add (h : Valid m u v w y P) (k : Valid m u v w y Q) (d : Domain u v w y) :
    Valid m u v w y (P+Q) := by
  refine ⟨fun c => (h.1 c).add (k.1 c),?_⟩
  rw [Agrees,evaluate_add m d.left d.right h.1 k.1,
    evaluate_add m d.left' d.right' h.1 k.1,show evaluate m u v P = _ from h.2,show evaluate m u v Q = _ from k.2]

lemma Valid.sub (h : Valid m u v w y P) (k : Valid m u v w y Q) (d : Domain u v w y) :
    Valid m u v w y (P-Q) := by
  refine ⟨fun c => (h.1 c).sub (k.1 c),?_⟩
  rw [Agrees,evaluate_sub m d.left d.right h.1 k.1,
    evaluate_sub m d.left' d.right' h.1 k.1,show evaluate m u v P = _ from h.2,show evaluate m u v Q = _ from k.2]

lemma Valid.scale (h : Valid m u v w y P) (a : ℂ) : Valid m u v w y (a • P) := by
  refine ⟨fun c => (Growth.const a).mul (h.1 c),?_⟩
  rw [Agrees,evaluate_scale,evaluate_scale,show evaluate m u v P = _ from h.2]

end SpinGap.Pilot.Locality
