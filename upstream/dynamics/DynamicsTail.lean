module

public import DynamicsOffset
public import DynamicsWord

@[expose] public section

/-! A single oscillating line suffices for decay of each nonempty
sector, uniformly with respect to the remaining phase. -/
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

variable {x : ℕ → H4}

lemma move_quick (m : ℝ) (p : H4) (hu : Quick u) : Quick (move m p u) := by
  intro n
  have hg : Growth (fun z => wave p (total m n z)) :=
    ⟨(wave_fixed _).comp (total_cont m n),0,1,zero_le_one,fun z => by rw [wave_norm,pow_zero,one_mul]⟩
  simpa only [move,phase,total,mul_comm (u _)] using! (hu n).times hg

lemma tail_decay (hm : 0 < m) (hu : Quick u) (hv : Quick v)
    (he : ∀ n, x n 3 = 0) (ht : Tendsto (fun n => ‖spatial (x n)‖) atTop atTop)
    (l : Fock.Momenta) :
    Tendsto (fun i => ∫ k, conj (u (k::l)) * move m (x i) v (k::l) ∂σ m) atTop (𝓝 0) := by
  have h := one_decay hm ((hu.head.fixed l).conjugate.mul (hv.head.fixed l)) he ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply (tendsto_zero_iff_norm_tendsto_zero.mp h).congr'
  filter_upwards with i
  have heq (k : Space3) : conj (u (k::l)) * move m (x i) v (k::l) =
      phase m (x i) l * (wave (x i) (point m k) * (conj (u (k::l)) * v (k::l))) := by
    rw [move,phase_cons]
    ring
  simp only [heq,integral_const_mul,norm_mul,phase,wave_norm,one_mul]

theorem sector_decay (hm : 0 < m) (hu : Quick u) (hv : Quick v)
    (he : ∀ n, x n 3 = 0) (ht : Tendsto (fun n => ‖spatial (x n)‖) atTop atTop)
    (n : ℕ) : Tendsto (fun i => overlap m (n+1) u (move m (x i) v)) atTop (𝓝 0) := by
  let μ := (σ m).prod (sector m n)
  let A (w : Fock.State) (z : Space3 × Tuple n) :=
    conj (u (z.1::List.ofFn z.2)) * w (z.1::List.ofFn z.2)
  have hi (w : Fock.State) (hw : Quick w) : Integrable (A w) μ :=
    (hu.head n).cross (hw.head n) μ
  let b (z : Tuple n) := ∫ k, ‖A v (k,z)‖ ∂σ m
  let F (i : ℕ) (z : Tuple n) := ∫ k, A (move m (x i) v) (k,z) ∂σ m
  have hF : Tendsto (fun i => ∫ z, F i z ∂sector m n) atTop
      (𝓝 (∫ _z, (0:ℂ) ∂sector m n)) := by
    apply tendsto_integral_filter_of_dominated_convergence b _ _ (hi v hv).norm.integral_prod_right
      (ae_of_all _ fun z => tail_decay hm hu hv he ht (List.ofFn z))
    · exact Eventually.of_forall fun i =>
        (hi _ (move_quick m (x i) hv)).integral_prod_right.aestronglyMeasurable
    · refine Eventually.of_forall fun i => ae_of_all _ fun z => ?_
      apply (norm_integral_le_integral_norm _).trans_eq
      simp only [b,A,move,norm_mul,phase,wave_norm,one_mul]
  rw [integral_zero] at hF
  apply hF.congr'
  filter_upwards with i
  rw [overlap,average_cons]
  exact (integral_prod_symm _ (hi _ (move_quick m (x i) hv))).symm

end SpinGap.Pilot.Dynamics
