module

public import FockWords

@[expose] public section

/-! The field operators on the vacuum and the one-particle kernel.
No spectral or locality assumption is used. -/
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

lemma vacuum_destroy (m : ℝ) (a : Space3 → ℂ) : destroy m a vacuum = fun _ => 0 := by
  funext _
  simp [destroy,absorb,vacuum]

lemma vacuum_pair_in (m : ℝ) (K : Pair → ℂ) : destroyPair m K vacuum = fun _ => 0 := by
  funext _
  simp [destroyPair,destroy,absorb,vacuum]

lemma vacuum_exchange (m : ℝ) (K : Pair → ℂ) : exchange m K vacuum = fun _ => 0 := by
  funext l
  apply emit_zero
  intro k r _
  rw [vacuum_destroy]

lemma vacuum_field (m : ℝ) (f : SpaceTest) : field m f vacuum = create (scalar m f) vacuum := by
  funext l
  rw [field,vacuum_destroy,add_zero]

lemma vacuum_tensor (m : ℝ) (i j : Ix) (f : SpaceTest) : tensor m i j f vacuum =
    fun l => (2:ℂ)⁻¹ * createPair (outgoing m i j f) vacuum l := by
  funext l
  simp only [tensor,vacuum_pair_in,vacuum_exchange,mul_zero,add_zero]

@[simp] lemma create_one (a : Space3 → ℂ) (k : Space3) :
    create a vacuum [k] = a k := by simp [create,emit_cons,vacuum]

lemma field_one (m : ℝ) (f : SpaceTest) (k : Space3) :
    field m f vacuum [k] = scalar m f k := by rw [vacuum_field,create_one]

lemma tensor_two (m : ℝ) (i j : Ix) (f : SpaceTest) (k l : Space3) :
    tensor m i j f vacuum [k,l] = outgoing m i j f (k,l) := by
  rw [vacuum_tensor]
  simp only [createPair,emit_cons,emit_nil,add_zero,create_one,row,outgoing_symm m i j f l k]
  ring

lemma φ_vector (m : ℝ) (f : SpaceTest) : vector m [(φ,f)] = field m f vacuum := by
  rw [vector,φ,act_basis]
  rfl

lemma T_vector (m : ℝ) (i j : Ix) (f : SpaceTest) :
    vector m [(T i j,f)] = tensor m i j f vacuum := by
  rw [vector,T,act_basis]
  rfl

lemma scalar_centered (m : ℝ) (f : SpaceTest) : (data m).W [(φ,f)] = 0 := by
  change vector m [(φ,f)] [] = _
  rw [φ_vector,vacuum_field]
  rfl

lemma tensor_centered (m : ℝ) (i j : Ix) (f : SpaceTest) : (data m).W [(T i j,f)] = 0 := by
  change vector m [(T i j,f)] [] = _
  rw [T_vector,vacuum_tensor]
  simp [createPair]

theorem scalar_form (m : ℝ) : ScalarForm (data m) m φ := by
  intro f g
  change value m (dagger adj [(φ,f)] ++ [(φ,g)]) = _
  rw [dagger_cons]
  change act m (adj φ) (Corr.adj f) (vector m [(φ,g)]) [] = _
  rw [φ_vector,φ,adj_basis,act_basis]
  change field m (Corr.adj f) (field m g vacuum) [] = _
  rw [field,← scalar_star]
  simp only [create,emit_nil,zero_add,destroy,absorb,field_one,gram]

end SpinGap.Pilot.Fock
