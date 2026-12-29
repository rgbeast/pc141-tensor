module

public import CausalPosition

@[expose] public section

/-! The test function is integrated first by absolute convergence
for every strictly positive damping parameter. -/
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

open Reeh (response response_apply)

lemma opposite_wave (x p : H4) : wave (-x) p = wave x (-p) := by
  simp [wave]

lemma plane_int (f : SpaceTest) (p : H4) :
    Integrable (fun x => f x * wave x p) := by
  have h := wave_continuous.comp ((continuous_id (X := H4)).prodMk (continuous_const (y := p)))
  exact f.integrable.norm.mono' (f.continuous.mul h).aestronglyMeasurable
    (ae_of_all _ fun _ => by rw [norm_mul,wave_norm,mul_one])

lemma damped_int (m : ℝ) (hs : 0 < s) (x : H4) :
    Integrable (fun k => (damping m s k : ℂ) * wave x (point m k)) (σ m) := by
  apply (damp_int hs m).mono'
    (((damp_rapid hs m).cont.fun_mul ((wave_fixed x).comp (point_cont _))).aestronglyMeasurable)
  filter_upwards with k
  rw [norm_mul,comp_apply,wave_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg (show
    0 ≤ damping m s k from (Real.exp_pos _).le)]

def pair (m s : ℝ) (f : SpaceTest) (x : H4) (k : Space3) :=
  f x * ((damping m s k : ℂ) * wave x (point m k) -
    (damping m s k : ℂ) * wave (-x) (point m k))

lemma pair_int (m : ℝ) (hs : 0 < s) (f : SpaceTest) :
    Integrable (uncurry (pair m s f)) (volume.prod (σ m)) := by
  have h := (damp_rapid hs m).cont.comp (continuous_snd (X := H4))
  have v := wave_continuous.comp (continuous_fst.prodMk ((point_cont m).comp continuous_snd))
  have w := wave_continuous.comp (continuous_fst.neg.prodMk ((point_cont m).comp continuous_snd))
  apply (f.integrable.norm.mul_prod ((damp_int hs m).add (damp_int hs m))).mono'
    (((f.continuous.comp continuous_fst).mul ((h.mul v).sub (h.mul w))).aestronglyMeasurable)
  filter_upwards with z
  dsimp only [comp_apply,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.neg_apply]
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
  simp only [norm_mul,wave_norm,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (show 0 ≤ damping m s z.2 from (Real.exp_pos _).le),le_refl]

def smeared (m : ℝ) (f : SpaceTest) (s : ℝ) :=
  ∫ k, (damping m s k : ℂ) * (scalar m f k - negative m f k) ∂σ m

theorem position_eq (m : ℝ) (hs : 0 < s) (f : SpaceTest) : position m f s = smeared m f s := by
  calc
    _ = ∫ x, ∫ k, pair m s f x k ∂σ m := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [pair,integral_const_mul,integral_sub (damped_int m hs x) (damped_int m hs (-x)),
        propagator]
    _ = ∫ k, (∫ x, pair m s f x k) ∂σ m := integral_integral_swap (pair_int m hs f)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with k
      rw [scalar,negative,response_apply,response_apply,← integral_sub (plane_int _ _) (plane_int _ _),
        ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      rw [pair,opposite_wave]
      ring

end SpinGap.Pilot.Causal
