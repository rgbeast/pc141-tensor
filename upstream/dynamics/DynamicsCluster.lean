module

public import DynamicsTail
public import DynamicsJoint

@[expose] public section

/-! Clustering along every escaping spatial sequence, and the precise
remaining space-time hypotheses on the joint functional. -/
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

theorem bracket_limit (hm : 0 < m) (hu : Good u) (hv : Quick v)
    (he : ∀ n, x n 3 = 0) (ht : Tendsto (fun n => ‖spatial (x n)‖) atTop atTop) :
    Tendsto (fun i => bracket m u (move m (x i) v)) atTop (𝓝 (conj (u []) * v [])) := by
  obtain ⟨N,hN⟩ := bracket_finite m hu.short
  let b (n : ℕ) := if n = 0 then conj (u []) * v [] else 0
  have hb : (∑ n ∈ Finset.range (N+1), b n) = conj (u []) * v [] := by simp [b]
  simp_rw [hN]
  rw [← hb]
  apply tendsto_finsetSum
  rintro (_|n) _
  · simp only [part_zero,move,phase_nil,one_mul,b,ite_eq_left rfl]
    exact tendsto_const_nhds
  simpa only [part,b,Nat.succ_ne_zero,ite_false,zero_div] using!
    (sector_decay hm hu.quick hv he ht n).div_const ((n+1).factorial : ℂ)

theorem cluster (hm : 0 < m) (he : ∀ n, x n 3 = 0)
    (ht : Tendsto (fun n => ‖spatial (x n)‖) atTop atTop) :
    Cluster.Factor (Fock.data m) atTop x := by
  intro l r
  simp only [coefficient_eq]
  exact bracket_limit hm (vector_good m l) (vector_good m r).quick he ht

theorem sequence (hm : 0 < m) : Cluster.SomeSequence (Fock.data m) := by
  let x (n : ℕ) : H4 := WithLp.toLp 2 ![n,0,0,0]
  have he (n) : ‖spatial (x n)‖ = (n : ℝ) := by
    have e : ‖spatial (x n)‖^2 = (n:ℝ)^2 := by rw [magnitude]; simp [x,pow_two]
    nlinarith [norm_nonneg (spatial (x n)),(Nat.cast_nonneg (α := ℝ) n)]
  refine ⟨x,cluster hm (fun _ => rfl) ?_⟩
  simp_rw [he]
  exact tendsto_natCast_atTop_atTop

theorem conditions_iff (hm : 0 < m) (R : Labels Label) :
    Conditions (Fock.data m) R ↔ (Fock.data m).Covariant R ∧ (Fock.data m).Local :=
  ⟨fun h => ⟨h.covariant,h.locality⟩,fun h => ⟨h.1,h.2,forward hm,sequence hm⟩⟩

end SpinGap.Pilot.Dynamics
