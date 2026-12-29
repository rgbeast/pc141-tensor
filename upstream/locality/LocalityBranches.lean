module

public import LocalityNormal

@[expose] public section

/-! Four signed shell combinations. Reversing the order of the two
mixed lines gives the second exchange contribution. -/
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

abbrev Branch := Bool × Bool
abbrev Symbol := Branch → Pair → ℂ

def shellPoint (m : ℝ) : Bool → Space3 → H4
  | true => point m
  | false => fun k => -point m k

def sumPoint (m : ℝ) (c : Branch) (z : Pair) :=
  shellPoint m c.1 z.1 + shellPoint m c.2 z.2

def weight (m : ℝ) (u v : Fock.State) : Branch → Pair → ℂ
  | (true,true) => produce m u v
  | (false,false) => remove m u v
  | (true,false) => interchange m u v
  | (false,true) => fun z => interchange m u v z.swap

def evaluate (m : ℝ) (u v : Fock.State) (P : Symbol) :=
  ∑ c, weigh m (weight m u v c) (P c)

lemma branch_sum (f : Branch → ℂ) : (∑ c, f c) =
    f (true,true) + f (false,false) + f (true,false) + f (false,true) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  ring

lemma shellPoint_cont (m : ℝ) (a : Bool) : Continuous (shellPoint m a) := by
  cases a
  · exact (point_cont m).neg
  exact point_cont m

lemma sumPoint_cont (m : ℝ) (c : Branch) : Continuous (sumPoint m c) :=
  ((shellPoint_cont _ _).comp continuous_fst).add ((shellPoint_cont _ _).comp continuous_snd)

lemma weight_rapid (m : ℝ) (hu : Good u) (hv : Good v) (c : Branch) : Rapid (weight m u v c) := by
  rcases c with ⟨_|_,_|_⟩
  · exact remove_rapid m hu hv
  · exact rapid_swap (interchange_rapid m hu hv)
  · exact interchange_rapid m hu hv
  exact produce_rapid m hu hv

def factor (m : ℝ) (f g : SpaceTest) (c : Branch) (z : Pair) :=
  response (shellPoint m c.1 z.1) f * response (shellPoint m c.2 z.2) g

theorem normal_symbol (m : ℝ) (f g : SpaceTest) (hu : Good u) (hv : Good v) :
    bracket m u (normal m f g v) = evaluate m u v (factor m f g) := by
  rw [read_normal m f g hu hv,evaluate,branch_sum]
  have h := weigh_swap m (interchange m u v) (outer (scalar m g) (negative m f))
  have he : factor m f g (false,true) = fun z => outer (scalar m g) (negative m f) z.swap := by
    funext z
    exact mul_comm _ _
  rw [← h,he]
  rfl

end SpinGap.Pilot.Locality
