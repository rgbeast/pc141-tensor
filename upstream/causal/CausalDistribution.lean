module

public import CausalFubini

@[expose] public section

/-! The Pauli–Jordan distribution annihilates every compact Schwartz
test supported outside the closed double light cone. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Causal
open Profile Last Last.Bochner
open Shell Fock Reconstruction
open Corr (SpaceTest)
open Flux (Ix)
open Complex (I)
open Pairing (dot)
open FreeScalar (energy)
open Covariance (four)
variable {m s t r a b : ℝ} {d : Axis} {k : Space3} {z : ℂ} {x : H4}

variable {f : SpaceTest}

lemma damp_unit (m : ℝ) (hs : 0 < s) (k : Space3) :
    ‖(damping m s k : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ damping m s k from
    (Real.exp_pos _).le),damping,Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg hs.le (energy_pos _ _))

theorem momentum_limit (m : ℝ) (f : SpaceTest) :
    Tendsto (smeared m f) (𝓝[>] 0)
      (𝓝 (∫ k, scalar m f k - negative m f k ∂σ m)) := by
  have h := (scalar_rapid m f).sub (negative_rapid m f)
  unfold smeared
  apply tendsto_integral_filter_of_dominated_convergence _ _ _ (h.integrable (σ m)).norm
  · filter_upwards with k
    have hc : Continuous (fun s => (damping m s k : ℂ)) := by unfold damping; fun_prop
    have he := ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).mul
      (tendsto_const_nhds (x := scalar m f k - negative m f k))
    simpa [damping] using! he
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact ((damp_rapid hs m).cont.mul h.cont).aestronglyMeasurable
  filter_upwards [self_mem_nhdsWithin] with s hs
  filter_upwards with k
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (damp_unit _ hs _)

theorem pauli_jordan (hm : 0 < m) (hf : HasCompactSupport ⇑f)
    (hx : ∀ x ∈ tsupport f, square x < 0) :
    (∫ k, scalar m f k ∂σ m) = ∫ k, negative m f k ∂σ m := by
  have h : position m f =ᶠ[𝓝[>] 0] smeared m f := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact position_eq m hs f
  have he := tendsto_nhds_unique (momentum_limit m f) ((position_limit hm hf hx).congr' h)
  rwa [integral_sub ((scalar_rapid m f).integrable _) ((negative_rapid m f).integrable _),
    sub_eq_zero] at he

end SpinGap.Pilot.Causal
