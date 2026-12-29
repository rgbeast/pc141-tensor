module

public import FockLabels

@[expose] public section

/-! Construction of the joint smeared vacuum functional. Polynomial
positivity and continuity hold for every word length. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Fock
open Profile Last Last.Bochner
open Shell
variable {n : ℕ} {u v : State} {A B : Kernel} {m : ℝ}

variable {a b : Space3 → ℂ} {K L : FreeScalar.Pair → ℂ}

open FreeScalar
open Reeh (response)
open Corr (SpaceTest)
open Flux (Ix)
variable {f g : SpaceTest} {i j : Ix}

open Reconstruction
variable {l r : Words Label} {c d : Label}

def vector (m : ℝ) : Words Label → State
  | [] => vacuum
  | (c,f)::l => act m c f (vector m l)

theorem vector_good (m : ℝ) (l : Words Label) : Good (vector m l) := by
  induction l with
  | nil => exact good_vacuum
  | cons p l ih => exact ih.act m p.1 p.2

def value (m : ℝ) (l : Words Label) := vector m l []

lemma dagger_cons (c : Label) (f : SpaceTest) (l : Words Label) :
    dagger adj ((c,f)::l) = dagger adj l ++ [(adj c,Corr.adj f)] := by
  simp [dagger]

lemma reverse_bracket (m : ℝ) (l r : Words Label) :
    value m (dagger adj l ++ r) = bracket m (vector m l) (vector m r) := by
  induction l generalizing r with
  | nil => exact (bracket_vacuum m _).symm
  | cons p l ih =>
    obtain ⟨c,f⟩ := p
    rw [dagger_cons,List.append_assoc,List.singleton_append,ih,vector,vector,
      act_adjoint m _ _ (vector_good _ _) (vector_good _ _),adj_involution,Corr.adj_involutive]

lemma twice (l : Words Label) : dagger adj (dagger adj l) = l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨c,f⟩ := p
    rw [dagger_cons]
    simp only [dagger,List.reverse_append,List.reverse_singleton,
      List.map_cons,List.singleton_append,adj_involution c,Corr.adj_involutive]
    exact congrArg (fun r => (c,f)::r) ih

lemma matrix_entry (m : ℝ) (l r : Words Label) (c : Label) (f : SpaceTest) :
    value m (l ++ (c,f)::r) =
      bracket m (vector m (dagger adj l)) (act m c f (vector m r)) := by
  rw [← show vector m ((c,f)::r) = act m c f (vector m r) from rfl,← reverse_bracket,twice]

def evaluation (m : ℝ) (l r : Words Label) (c : Label) : SpaceTest →L[ℂ] ℂ :=
  (bracket_slot m (vector_good m (dagger adj l))
    (z := fun f => act m c f (vector m r))
    (fun f => ((vector_good m r).act m c f).quick)
    (act_slot m c (vector_good m r))).map

lemma evaluation_apply (m : ℝ) (l r : Words Label) (c : Label) (f : SpaceTest) :
    evaluation m l r c f = ∑ i, c i * bracket m (vector m (dagger adj l))
      (channel m i f (vector m r)) := by
  change bracket m (vector m (dagger adj l)) (act m c f (vector m r)) = _
  unfold act
  rw [bracket_sum m _ (vector_good _ _) (fun i => ((vector_good m r).channel m i f).scale (c i))]
  simp only [bracket_scale]

def slotMap (m : ℝ) (l r : Words Label) : Label →ₗ[ℂ] SpaceTest →L[ℂ] ℂ where
  toFun := evaluation m l r
  map_add' c d := by
    apply ContinuousLinearMap.ext
    intro f
    simp only [evaluation_apply,Pi.add_apply,add_mul,Finset.sum_add_distrib,
      add_apply]
  map_smul' a c := by
    apply ContinuousLinearMap.ext
    intro f
    simp only [evaluation_apply,Pi.smul_apply,smul_apply,
      smul_eq_mul,Finset.mul_sum,mul_assoc,RingHom.id_apply]

theorem vacuum_positive (m : ℝ) :
    KernelPositive (fun l r => value m (dagger adj l ++ r)) := by
  simp only [reverse_bracket]
  exact positive m (vector_good m)

def data (m : ℝ) : Functionals Label where
  W := value m
  A := adj
  involution := adj_involution
  normalized := rfl
  positive := vacuum_positive m
  slots := fun l r => ⟨slotMap m l r,matrix_entry m l r⟩

theorem gram_value (m : ℝ) (l r : Words Label) :
    (data m).kernel l r = bracket m (vector m l) (vector m r) := reverse_bracket m l r

end SpinGap.Pilot.Fock
