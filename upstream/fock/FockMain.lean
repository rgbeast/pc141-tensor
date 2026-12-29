module

public import FockTensor

@[expose] public section

/-! A single positive tempered word functional realizing both kernels.
No covariance, causality or commutator statement is assumed here. -/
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

lemma scalar_weight (m : ℝ) (f : SpaceTest) :
    (data m).kernel [(φ,f)] [(φ,f)] = ↑(∫ k, ‖scalar m f k‖^2 ∂σ m) := by
  rw [scalar_form m f f,gram]
  refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ) (μ := σ m) (f := fun k => ‖scalar m f k‖^2))
  apply integral_congr_ae
  filter_upwards with k
  rw [mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rfl

lemma variance (hm : 0 < m) (hf : scalar m f 0 ≠ 0) :
    (data m).kernel [(φ,f)] [(φ,f)] ≠
      conj ((data m).W [(φ,f)]) * (data m).W [(φ,f)] := by
  have : (σ m).IsOpenPosMeasure := ⟨fun _ => shell_open hm⟩
  rw [scalar_weight,scalar_centered,mul_zero]
  apply Complex.ofReal_ne_zero.mpr
  exact (integral_pos_of_integrable_nonneg_nonzero
    ((scalar_rapid m f).cont.norm.pow 2) ((scalar_rapid m f).squared (σ m))
    (fun _ => _root_.sq_nonneg _) (x := 0) (pow_ne_zero _ (norm_ne_zero_iff.mpr hf))).ne'

theorem excited (hm : 0 < m) : (data m).Excited := by
  refine ⟨[(φ,TensorWightman.QFT.Wightman.System.smear Pilot.heat)],variance hm ?_⟩
  rw [scalar,response_heat (point_future _ _)]
  exact Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'

theorem realization (hm : 0 < m) :
    (data m).Excited ∧ ScalarForm (data m) m φ ∧ TensorForm (data m) m T ∧
    Particle (data m) m [(φ,TensorWightman.QFT.Wightman.System.smear Pilot.heat)] ∧ Pairs (data m) m T :=
  ⟨excited hm,scalar_form m,tensor_form m,(scalar_form m).heat hm,
    (tensor_form m).pairs (fun _ _ => adj_basis _)⟩

theorem spin_coefficient (m : ℝ) :
    Wightman.FieldsOn.probeCoefficient (data m).W shiftTest T =
      charFun ((pairMeasure m).map (two m)) :=
  (tensor_form m).probe_law (fun _ _ => adj_basis _)

end SpinGap.Pilot.Fock
