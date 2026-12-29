module

public import LocalityTrace

@[expose] public section

/-! A Fourier inversion step in weak matrix elements. The rapid
coefficient controls all growth from the pointwise stress symbol. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Locality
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
open Wightman Causal
variable {u v : Fock.State} {α β : Space3 → ℂ} {f g : SpaceTest} {l : Fock.Momenta}
open Reeh (response response_apply response_bound response_continuous response_shift)
variable {B C : Pair → ℂ}
variable {c : Bool × Bool} {w y : Fock.State} {P Q : (Bool × Bool) → Pair → ℂ}
open ChargeBoundary (center center_small center_compact localBump)
variable {a b : Option Ix}

def raw (f : SpaceTest) (q : Pair → H4) (B K : Pair → ℂ) (x : H4) (z : Pair) :=
  f x * (B z * (wave x (q z) * K z))

lemma raw_integrable (m : ℝ) (f : SpaceTest) {q : Pair → H4} (hq : Continuous q)
    (hB : Rapid B) (hK : Growth K) :
    Integrable (uncurry (raw f q B K)) (volume.prod (pairs m)) := by
  have hc : Continuous (uncurry (raw f q B K)) := by
    have hw := wave_continuous.comp (continuous_fst.prodMk (hq.comp continuous_snd))
    exact (f.continuous.comp continuous_fst).mul ((hB.cont.comp continuous_snd).mul
      (hw.mul (hK.cont.comp continuous_snd)))
  apply (f.integrable.norm.mul_prod ((hB.times hK).integrable (pairs m)).norm).mono'
    hc.aestronglyMeasurable
  filter_upwards with z
  simp only [uncurry_def,raw,norm_mul,wave_norm,one_mul,le_refl]

lemma weigh_smear (m : ℝ) (f : SpaceTest) {q : Pair → H4} (hq : Continuous q)
    (hB : Rapid B) (hK : Growth K) :
    weigh m B (fun z => response (q z) f * K z) =
      ∫ x, f x * weigh m B (fun z => wave x (q z) * K z) := by
  have h := integral_integral_swap (raw_integrable m f hq hB hK)
  calc
    _ = ∫ z, (∫ x, raw f q B K x z) ∂pairs m := by
      apply integral_congr_ae
      filter_upwards with z
      rw [response_apply,← integral_mul_const,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      unfold raw
      ring
    _ = _ := by rw [← h]; simp only [raw,weigh,integral_const_mul]

theorem evaluate_smear (m : ℝ) (f : SpaceTest) (hu : Good u) (hv : Good v) (h : Bounded P) :
    evaluate m u v (multiply m f P) = ∫ x, f x * evaluate m u v (phase m x P) := by
  have hi (c : Branch) (_ : c ∈ (Finset.univ : Finset Branch)) :
      Integrable (fun x => f x * weigh m (weight m u v c) (phase m x P c)) := by
    have e := (raw_integrable m f (sumPoint_cont m c) (weight_rapid m hu hv c)
      (h c)).integral_prod_left
    simpa only [uncurry_def,raw,integral_const_mul,weigh,phase] using! e
  unfold evaluate
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ hi]
  apply Finset.sum_congr rfl
  intro c _
  exact weigh_smear m f (sumPoint_cont m c) (weight_rapid m hu hv c) (h c)

end SpinGap.Pilot.Locality
