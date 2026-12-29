module

public import DynamicsChar

@[expose] public section

/-! A translation proof of Fourier decay for continuous integrable
amplitudes. Only an asymptotically small half-period is needed. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Dynamics
open Profile Last Last.Bochner
open Shell Fock Reconstruction
open Corr (SpaceTest)
open Flux (Ix)
variable {n : ℕ} {u v : Fock.State} {A B : Fock.Kernel} {m : ℝ}
    {f g : SpaceTest} {c : Label} {l r : Words Label}

variable {X : Type} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddRightInvariant] {a : X → ℂ} {z : ℕ → X}
    {e : ℕ → X → ℂ}

lemma translation_l1 (hc : Continuous a) (hi : Integrable a μ) (hz : Tendsto z atTop (𝓝 0)) :
    Tendsto (fun n => ∫ k, ‖a (k+z n) - a k‖ ∂μ) atTop (𝓝 0) := by
  let F (n : ℕ) (k : X) := ‖a (k+z n)‖ - ‖a (k+z n) - a k‖
  have ht : Tendsto (fun n => ∫ k, F n k ∂μ) atTop (𝓝 (∫ k, ‖a k‖ ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun k => ‖a k‖) _ _ hi.norm
    · filter_upwards with k
      have hk : Tendsto (fun n => a (k+z n)) atTop (𝓝 (a k)) := by
        simpa using! (hc.tendsto (k+0)).comp (tendsto_const_nhds.add hz)
      simpa [F] using! hk.norm.sub ((hk.sub (tendsto_const_nhds (x := a k))).norm)
    · exact Eventually.of_forall fun n => (show Continuous (F n) by dsimp only [F]; fun_prop).aestronglyMeasurable
    · exact Eventually.of_forall fun n => ae_of_all _ fun k => by
        simpa [F] using! abs_norm_sub_norm_le (a (k+z n)) (a (k+z n)-a k)
  have h := (tendsto_const_nhds (x := ∫ k, ‖a k‖ ∂μ)).sub ht
  rw [sub_self] at h
  apply h.congr'
  filter_upwards with n
  have hk : Integrable (fun k => a (k+z n)) μ :=
    ((measurePreserving_add_right μ (z n)).integrable_comp hi.1).mpr hi
  have hd : Integrable (fun k => ‖a (k+z n) - a k‖) μ := (hk.sub hi).norm
  dsimp only [F]
  rw [integral_sub hk.norm hd,integral_add_right_eq_self (μ := μ) (fun k => ‖a k‖),
    sub_sub_cancel]

theorem vanishing (hc : Continuous a) (hi : Integrable a μ)
    (hz : Tendsto z atTop (𝓝 0)) (he : ∀ n, Continuous (e n)) (hb : ∀ n k, ‖e n k‖ = 1)
    (hf : ∀ᶠ n in atTop, ∀ k, e n (k+z n) = -e n k) :
    Tendsto (fun n => ∫ k, e n k * a k ∂μ) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (translation_l1 hc hi hz)
  filter_upwards [hf] with n hn
  let b (k : X) := e n k * a k
  have hi' : Integrable b μ := hi.norm.mono' ((he n).mul hc).aestronglyMeasurable
    (ae_of_all _ fun k => by simp only [b,norm_mul,hb,one_mul,le_refl])
  have ht : Integrable (fun k => b (k+z n)) μ :=
    ((measurePreserving_add_right μ (z n)).integrable_comp hi'.1).mpr hi'
  have h := norm_integral_le_integral_norm (μ := μ) (fun k => b (k+z n) + b k)
  rw [integral_add ht hi',integral_add_right_eq_self,← two_smul ℝ,norm_smul,Real.norm_of_nonneg
    (by norm_num : (0:ℝ) ≤ 2)] at h
  have heq (k : X) : ‖b (k+z n) + b k‖ = ‖a (k+z n)-a k‖ := by
    rw [show b (k+z n) + b k = -e n k * (a (k+z n)-a k) by dsimp [b]; rw [hn]; ring,
      norm_mul,norm_neg,hb,one_mul]
  simp only [heq] at h
  exact le_trans (show ‖∫ k, b k ∂μ‖ ≤ 2*‖∫ k, b k ∂μ‖ by linarith [norm_nonneg (∫ k, b k ∂μ)]) h

end SpinGap.Pilot.Dynamics
