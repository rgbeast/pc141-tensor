module

public import CausalTurn

@[expose] public section

/-! A regularized Fourier integral has a continuous extension at zero
damping on the spacelike region. Its imaginary part vanishes there. -/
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

open Dynamics (xyz spatial_sq)

def propagator (m s : ℝ) (x : H4) :=
  ∫ k, (damping m s k : ℂ) * wave x (point m k) ∂σ m

lemma prop_cont (hs : 0 < s) (m : ℝ) : Continuous (propagator m s) := by
  unfold propagator
  have h := (damp_rapid hs m).cont
  have hc (k : Space3) : Continuous (fun x : H4 => (damping m s k : ℂ) * wave x (point m k)) :=
    by
      have h' := wave_continuous.comp ((continuous_id (X := H4)).prodMk (continuous_const (y := point m k)))
      exact (continuous_const (y := (damping m s k : ℂ))).mul h'
  refine continuous_of_dominated (F := fun (x : H4) k => (damping m s k : ℂ) * wave x (point m k)) (fun x =>
    (h.mul ((wave_fixed x).comp (point_cont _))).aestronglyMeasurable)
    (fun x => ae_of_all _ fun k => ?_) (damp_int hs m)
    (ae_of_all _ hc)
  rw [norm_mul,wave_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg (show
    0 ≤ damping m s k from (Real.exp_pos _).le)]

lemma direction (hx : 0 < ‖spatial x‖) : ∃ d : Axis, ‖spatial x‖ • d.e = xyz x := by
  let r := ‖spatial x‖
  have h : dot (r⁻¹ • xyz x) (r⁻¹ • xyz x) = 1 := by
    rw [dot_scal,dot_scale',← Spectrum.sq,← spatial_sq]
    dsimp only [r]
    field_simp
  exact ⟨⟨_,h⟩,smul_inv_smul₀ hx.ne' _⟩

lemma coordinates_phase (hx : r • d.e = xyz x) (m : ℝ) (k : Space3) :
    ⟪point m k,x⟫_ℝ = x 3 * energy m k + r * dot d.e k := by
  rw [← dot_scal,hx]
  simp [PiLp.inner_apply,Fin.sum_univ_four,point,dot,xyz]
  ring

lemma prop_path (hx : r • d.e = xyz x) (m s : ℝ) :
    propagator m s x = path m d (arg s (x 3+r)) (arg s (x 3-r)) 1 := by
  apply integral_congr_ae
  filter_upwards with k
  simp only [damping,wave,coordinates_phase hx,Complex.ofReal_exp,← Complex.exp_add,
    inv_one,mul_one,kernel,linear,plus,minus,arg]
  congr 1
  push_cast
  ring

theorem prop_turn (hm : 0 < m) (hs : 0 < s) (hx : |x 3| < r) (he : r • d.e = xyz x) :
    propagator m s x = turned m d (x 3) r s := by
  rw [prop_path he]
  exact (constant_path hm d (arg_wedge hs hx).1 (arg_wedge hs hx).2).symm

end SpinGap.Pilot.Causal
