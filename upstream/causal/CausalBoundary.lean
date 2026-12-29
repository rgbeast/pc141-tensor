module

public import CausalPropagator
public import TensorWightman.Cluster

@[expose] public section

/-! The spacelike boundary value is invariant under sign reversal.
The majorant is uniform on compact subsets away from the light cone. -/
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

def margin (x : H4) := TensorWightman.QFT.Cluster.margin x

lemma margin_cont : Continuous margin := by
  have k : Continuous spatial :=
    Pairing.basisChange.symm.continuous.comp (continuous_snd.comp pos.symm.continuous)
  exact k.norm.sub (show Continuous (fun q : H4 => |q 3|) by fun_prop)

lemma margin_pos (hx : square x < 0) : 0 < margin x := by
  rw [square] at hx
  apply sub_pos.mpr
  nlinarith [sq_abs (x 3),abs_nonneg (x 3),norm_nonneg (spatial x)]

lemma uniform_margin {S : Set H4} (hs : IsCompact S) (hx : ∀ x ∈ S, square x < 0) :
    ∃ a, 0 < a ∧ ∀ x ∈ S, a ≤ margin x := by
  rcases S.eq_empty_or_nonempty with h|h
  · exact ⟨1,zero_lt_one,by simp [h]⟩
  obtain ⟨x,hx',hmin⟩ := hs.exists_isMinOn h margin_cont.continuousOn
  exact ⟨_,margin_pos (hx _ hx'),fun _ hy => hmin hy⟩

lemma prop_bound (hm : 0 < m) (hs : 0 < s) (ha : 0 < a) (hx : a ≤ margin x) :
    ‖propagator m s x‖ ≤ ∫ k, damping m a k ∂σ m := by
  have h := sub_pos.mp (lt_of_lt_of_le ha hx)
  obtain ⟨d,he⟩ := direction ((abs_nonneg _).trans_lt h)
  rw [prop_turn hm hs h he]
  exact turned_bound ha hx _ _ _

lemma prop_opposite (m s : ℝ) (x : H4) :
    propagator m s (-x) = conj (propagator m s x) := by
  unfold propagator
  rw [← integral_conj]
  simp only [map_mul,Complex.conj_ofReal,wave_star]

theorem boundary (hm : 0 < m) (hx : square x < 0) :
    Tendsto (fun s => propagator m s x - propagator m s (-x)) (𝓝[>] 0) (𝓝 0) := by
  have h := sub_pos.mp (margin_pos hx)
  obtain ⟨d,he⟩ := direction ((abs_nonneg _).trans_lt h)
  have hl : Tendsto (fun s => propagator m s x) (𝓝[>] 0)
      (𝓝 (turned m d (x 3) ‖spatial x‖ 0)) := by
    apply (((turned_cont h m d).tendsto 0).mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (prop_turn hm hs h he).symm
  have hz := hl.sub (Complex.continuous_conj.continuousAt.tendsto.comp hl)
  simpa only [comp_apply,turned_real,sub_self,prop_opposite] using! hz

end SpinGap.Pilot.Causal
