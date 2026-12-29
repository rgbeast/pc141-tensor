module

public import NormalizationWeak

@[expose] public section

/-! At zero spatial transfer the two creation and two annihilation
symbols vanish. The mixed symbol is exactly twice the squared energy. -/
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
attribute [local instance] volumeSpace
variable {u v : Fock.State} {α β : Space3 → ℂ} {f g : SpaceTest} {l : Fock.Momenta}
variable {C : ℝ} {F : Space3 → ℂ} {B : Pair → ℂ} {L : Pair → H4}

open FreeScalar (line energy_sq)

lemma energy_neg (m : ℝ) (k : Space3) : energy m (-k) = energy m k := by
  simp [FreeScalar.energy,Spectrum.sq,dot]

lemma pair_zero (m : ℝ) (k : Space3) : FreeScalar.vertex m k (-k) 0 0 = 0 := by
  rw [FreeScalar.vertex,FreeScalar.product,energy_neg,dot_neg'']
  have hs : Polarization.metric 0 0 = 1 := rfl
  rw [hs,one_mul]
  change ↑(energy m k * energy m k - -dot k k + m^2 -
    energy m k * energy m (-k) - energy m (-k) * energy m k : ℝ) = (0:ℂ)
  rw [energy_neg,← pow_two,energy_sq,← Spectrum.sq]
  push_cast
  ring

lemma mixed_value (hm : 0 < m) (k : Space3) (b : ℂ) :
    (2 * ↑(energy m k) : ℂ)⁻¹ * (b * crossing m 0 0 (k,k)) =
      (energy m k : ℂ) * b := by
  rw [crossing_diag]
  change _ * (b * (2 * ↑(energy m k) * ↑(energy m k))) = _
  have he : (energy m k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hm.trans_le (FreeScalar.energy_floor _ _)).ne'
  field_simp

lemma out_limit (hm : 0 < m) (hq : q.b 0 = 1) (hB : Rapid B) :
    Tendsto (fun n => weigh m B (Fock.outgoing m 0 0 (expand q n).test)) atTop (𝓝 0) := by
  have h := (outgoing m).vertex_limit hm hq hB (vertex_growth m 0 0)
  simpa only [outgoing,zero_sub,pair_zero,mul_zero,zero_mul,integral_zero] using! h

lemma in_limit (hm : 0 < m) (hq : q.b 0 = 1) (hB : Rapid B) :
    Tendsto (fun n => weigh m B (Fock.incoming m 0 0 (expand q n).test)) atTop (𝓝 0) := by
  have h := (incoming m).vertex_limit hm hq hB (vertex_growth m 0 0)
  simpa only [incoming,sub_zero,pair_zero,mul_zero,zero_mul,integral_zero] using! h

lemma mixed_limit (hm : 0 < m) (hq : q.b 0 = 1) (hB : Rapid B) :
    Tendsto (fun n => weigh m B (scatter m 0 0 (expand q n).test)) atTop
      (𝓝 (∫ k, (energy m k : ℂ) * B (k,k) ∂σ m)) := by
  have h := (mixed m).vertex_limit hm hq hB (crossing_growth m 0 0)
  have he (k : Space3) : Fock.transfer m (k,k) 3 = 0 := by simp [Fock.transfer]
  simpa only [mixed,sub_zero,he,time_zero,mul_one,mixed_value hm] using! h

end SpinGap.Pilot.Normalization
