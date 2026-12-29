module

public import LocalityBranches

@[expose] public section

/-! The signed representation counts the mixed channel twice. The
factor one half is common to all four branches. -/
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

def vertex (m : ℝ) (i j : Ix) : Symbol
  | (true,true) => fun z => FreeScalar.vertex m z.1 z.2 i j
  | (false,false) => fun z => FreeScalar.vertex m z.1 z.2 i j
  | (true,false) => crossing m i j
  | (false,true) => crossing m i j

def multiply (m : ℝ) (f : SpaceTest) (P : Symbol) (c : Branch) (z : Pair) :=
  response (sumPoint m c z) f * P c z

def Bounded (P : Symbol) := ∀ c, Growth (P c)

lemma vertex_bounded (m : ℝ) (i j : Ix) : Bounded (vertex m i j) := by
  rintro ⟨_|_,_|_⟩
  · exact vertex_growth _ _ _
  · exact crossing_growth _ _ _
  · exact crossing_growth _ _ _
  exact vertex_growth _ _ _

lemma multiply_bounded (m : ℝ) (f : SpaceTest) (h : Bounded P) : Bounded (multiply m f P) :=
  fun c => (response_growth (sumPoint_cont _ _) f).mul (h c)

lemma multiply_branches (m : ℝ) (i j : Ix) (f : SpaceTest) :
    let E := multiply m f (vertex m i j)
    E (true,true) = outgoing m i j f ∧ E (false,false) = incoming m i j f ∧
      E (true,false) = scatter m i j f ∧ E (false,true) = fun z => scatter m i j f z.swap := by
  refine ⟨rfl,?_,rfl,?_⟩
  · funext z
    simp [multiply,vertex,sumPoint,shellPoint,incoming,Shell.two,add_comm]
  funext z
  obtain ⟨k,p⟩ := z
  simp only [multiply,vertex,sumPoint,shellPoint,scatter,Fock.transfer,sub_eq_add_neg,Prod.swap_prod_mk,
    add_comm (-point _ _),crossing_swap m i j p k]

theorem tensor_symbol (m : ℝ) (i j : Ix) (f : SpaceTest) (hu : Good u) (hv : Good v) :
    bracket m u (tensor m i j f v) =
      (2:ℂ)⁻¹ * evaluate m u v (multiply m f (vertex m i j)) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := multiply_branches m i j f
  rw [bracket_tensor m i j f hu hv,evaluate,branch_sum,h₁,h₂,h₃,h₄]
  simp only [weight,weigh_swap]
  ring

end SpinGap.Pilot.Locality
