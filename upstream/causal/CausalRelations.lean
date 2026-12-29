module

public import CausalLinear

@[expose] public section

/-! Two annihilations commute by Fubini. Moving an annihilation past
a creation produces precisely one scalar contraction. -/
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
open Wightman
variable {u v : Fock.State} {α β : Space3 → ℂ} {f g : SpaceTest} {l : Fock.Momenta}

lemma two_fixed (hu : Quick u) (l : Fock.Momenta) :
    Rapid (fun z : FreeScalar.Pair => u (z.2::z.1::l)) := by
  have hc : Continuous (fun z : FreeScalar.Pair => (z.1,(z.2,l.get))) :=
    continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
  have he (z : FreeScalar.Pair) : ‖z‖ ≤ ‖(z.1,(z.2,l.get))‖ := by
    simp only [Prod.norm_def]
    exact max_le_max le_rfl (le_max_left _ _)
  simpa only [List.ofFn_get] using! compose (two_in hu l.length) hc he

theorem commute_destroy (m : ℝ) (ha : Growth α) (hb : Growth β) (hu : Good u)
    (l : Fock.Momenta) :
    destroy m α (destroy m β u) l = destroy m β (destroy m α u) l := by
  have hr := (two_fixed hu.quick l).times
    ((hb.comp continuous_snd norm_snd_le).mul (ha.comp continuous_fst norm_fst_le))
  have hi : Integrable (uncurry (fun k j => α k * (β j * u (j::k::l))))
      ((σ m).prod (σ m)) := by
    have he (k j : Space3) : u (j::k::l) * (β j * α k) = α k * (β j * u (j::k::l)) := by ring
    simpa only [uncurry_def,he] using! hr.integrable ((σ m).prod (σ m))
  simp only [destroy,Fock.absorb,← integral_const_mul]
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with j
  apply integral_congr_ae
  filter_upwards with k
  rw [hu.symm (.swap _ _ _),mul_left_comm]

theorem normal_order (m : ℝ) (ha : Growth α) (hb : Rapid β) (hu : Good u)
    (l : Fock.Momenta) :
    destroy m α (create β u) l = create β (destroy m α u) l +
      (∫ k, α k * β k ∂σ m) * u l := by
  induction l generalizing u with
  | nil =>
    simp only [destroy,Fock.absorb,create,emit_cons,emit_nil,add_zero,zero_add,← mul_assoc,integral_mul_const]
  | cons k l ih =>
    change tailAt k (destroy m α (create β u)) l = _ + _
    have hv : Good (tailAt k u) := hu.head k
    rw [tail_destroy m _ (hu.create hb).symm,tail_create,
      destroy_add m ha (hu.scale _).quick (hv.create hb).quick,
      destroy_scale,ih hv,create_cons,tail_destroy m _ hu.symm]
    change _ + (_ + _ * u (k::l)) = _
    ring

end SpinGap.Pilot.Causal
