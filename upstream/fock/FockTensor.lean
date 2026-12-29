module

public import FockVacuum

@[expose] public section

/-! Recovery of the two-creation amplitude and its normalized Gram
kernel. The factor one half is the reciprocal of the pair factorial. -/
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

lemma tensor_apply (m : ℝ) (i j : Ix) (f : SpaceTest) (u : State) :
    tensor m i j f u [] = (2:ℂ)⁻¹ *
      ∫ k, ∫ l, incoming m i j f (k,l) * u [k,l] ∂σ m ∂σ m := by
  simp only [tensor,exchange,createPair,emit_nil,mul_zero,zero_add,add_zero,
    destroyPair,absorb,destroy,row]

lemma normalized_mode (m : ℝ) (i j : Ix) (f : SpaceTest) (x : Pair) :
    vertexMode m i j f x = outgoing m i j f x * (↑(Real.sqrt 2) : ℂ)⁻¹ := rfl

lemma square_factor (a b : ℂ) :
    conj (a * (↑(Real.sqrt 2) : ℂ)⁻¹) * (b * (↑(Real.sqrt 2) : ℂ)⁻¹) =
    (2:ℂ)⁻¹ * (conj a * b) := by
  have he : (↑(Real.sqrt 2) : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rw [map_mul,map_inv₀,Complex.conj_ofReal]
  calc
    _ = ((↑(Real.sqrt 2) : ℂ)^2)⁻¹ * (conj a * b) := by rw [← inv_pow]; ring
    _ = _ := by rw [he]

theorem tensor_form (m : ℝ) : TensorForm (data m) m T := by
  intro i j k l f g
  change value m (dagger adj [(T i j,f)] ++ [(T k l,g)]) = _
  rw [dagger_cons]
  change act m (adj (T i j)) (Corr.adj f) (vector m [(T k l,g)]) [] = _
  rw [T_vector,T,adj_basis,act_basis]
  change tensor m i j (Corr.adj f) (tensor m k l g vacuum) [] = _
  rw [tensor_apply,← outgoing_star]
  have hi := (outgoing_rapid m i j f).cross (outgoing_rapid m k l g) ((σ m).prod (σ m))
  simp only [tensor_two,starPair,gram,normalized_mode,square_factor,integral_const_mul]
  rw [integral_prod _ hi]

end SpinGap.Pilot.Fock
