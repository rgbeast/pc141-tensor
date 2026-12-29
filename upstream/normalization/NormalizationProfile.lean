module

public import LocalityMain

@[expose] public section

/-! Fourier separation of a compact time profile and a spatial plateau.
The time factor is continuous and has value one at zero. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Normalization
open Profile Last Last.Bochner
open Shell Fock Reconstruction
open Corr (SpaceTest)
open Flux (Ix)
open Complex (I)
open Pairing (dot)
open FreeScalar (energy)
open FreeScalar (Pair)
variable {K : Pair → ℂ} {A : Fock.Kernel}
variable {m : ℝ} {i j : Ix} {k p : Space3} {x : H4} {n : ℕ}
open Wightman Causal Locality
open ChargeBoundary (Plateau NearZero)
open Reeh (Window response response_apply Inside)
open Dynamics (xyz)
variable {q : Window} {a : ℝ}
local instance volumeSpace : dx.IsAddHaarMeasure := inferInstance
variable {u v : Fock.State} {α β : Space3 → ℂ} {f g : SpaceTest} {l : Fock.Momenta}

def osc (t : ℝ) := Complex.exp ((t:ℂ)*I)

lemma osc_cont : Continuous osc := (Complex.continuous_ofReal.mul continuous_const).cexp
lemma osc_norm (t : ℝ) : ‖osc t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma osc_add (s t : ℝ) : osc (s+t) = osc s * osc t := by
  simp only [osc,Complex.ofReal_add,add_mul,Complex.exp_add]

def time (q : Window) (a : ℝ) := ∫ t, (q.α t : ℂ) * osc (t*a)
def space (q : Window) (k : Space3) := ∫ y, osc (dot k y) * (q.b y : ℂ) ∂dx
def mass (q : Window) := ∫ t, ‖q.α t‖

lemma time_profile (q : Window) : Integrable q.α :=
  q.smooth.continuous.integrable_of_hasCompactSupport q.compact

lemma time_bound (q : Window) (a : ℝ) : ‖time q a‖ ≤ mass q := by
  apply norm_integral_le_of_norm_le (time_profile q).norm
  filter_upwards with t
  rw [norm_mul,osc_norm,mul_one,Complex.norm_real]

lemma time_cont (q : Window) : Continuous (time q) := by
  unfold time
  have hc := q.smooth.continuous
  have he (a : ℝ) : Continuous (fun t => (q.α t : ℂ) * osc (t*a)) :=
    (Complex.continuous_ofReal.comp hc).mul (osc_cont.comp (continuous_id.mul continuous_const))
  refine continuous_of_dominated (fun a => (he a).aestronglyMeasurable)
    (fun a => ae_of_all _ fun t => ?_) (time_profile q).norm
    (ae_of_all _ fun t => ?_)
  · rw [norm_mul,osc_norm,mul_one,Complex.norm_real]
  exact continuous_const.mul (osc_cont.comp (continuous_const.mul continuous_id))

lemma time_zero (q : Window) : time q 0 = 1 := by
  simp only [time,mul_zero,osc,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one]
  exact (integral_ofReal (𝕜 := ℂ) (μ := volume) (f := q.α)).trans (by rw [q.unit]; rfl)

lemma pos_measure : MeasurePreserving Last.pos ((volume : Measure ℝ).prod dx) volume := by
  have h := Shell.turn.symm.measurePreserving.comp ChargeBoundary.coords_volume
  have he : ⇑Shell.turn.symm ∘ coords = Last.pos := by
    funext z
    change Last.pos (coords.symm (coords z)) = _
    rw [coords.symm_apply_apply]
  rw [he] at h
  exact h

lemma wave_pos (p : H4) (t : ℝ) (y : Space3) :
    wave (Last.pos (t,y)) p = osc (t * p 3) * osc (dot (xyz p) y) := by
  rw [← osc_add,wave,osc]
  congr 3
  rw [show Last.pos (t,y) = WithLp.toLp 2 ![y.1,y.2.1,y.2.2,t] from rfl]
  simp [PiLp.inner_apply,Fin.sum_univ_four,dot,xyz]
  ring

lemma response_window (q : Window) (p : H4) :
    response p q.test = time q (p 3) * space q (xyz p) := by
  let F (x : H4) := q.test x * wave x p
  have hi : Integrable F := plane_int _ _
  have ht : Integrable (fun z => F (Last.pos z)) (volume.prod dx) :=
    (pos_measure.integrable_comp hi.aestronglyMeasurable).mpr hi
  rw [response_apply,← pos_measure.integral_comp
    Last.pos.toHomeomorph.toMeasurableEquiv.measurableEmbedding F,integral_prod _ ht,
    time,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with t
  rw [space,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [F,Window.test,ChargeBoundary.stress_test_value,wave_pos]
  change ↑(q.α t) * (q.b y : ℂ) * _ = _
  ring

end SpinGap.Pilot.Normalization
