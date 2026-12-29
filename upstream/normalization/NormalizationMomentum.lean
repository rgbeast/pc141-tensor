module

public import NormalizationDiagonal

@[expose] public section

/-! The weak limit is a single energy-weighted sum over all external
lines on the common finite-particle domain. -/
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

def energySum (m : ℝ) (v : Fock.State) :=
  emit fun k l => (energy m k : ℂ) * v (k::l)

lemma energy_fast (m : ℝ) (hv : Quick v) :
    Fast (fun k l => (energy m k : ℂ) * v (k::l)) :=
  destroy_fast (line_growth m 0) hv

lemma bracket_energy (m : ℝ) (hu : Good u) (hv : Good v) :
    bracket m u (energySum m v) =
      ∫ k, (energy m k : ℂ) * interchange m u v (k,k) ∂σ m := by
  rw [energySum,bracket_emit m hu (energy_fast m hv.quick)]
  simp only [bracket_scale]
  rfl

theorem charge_limit (hm : 0 < m) (hq : q.b 0 = 1) (hu : Good u) (hv : Good v) :
    Tendsto (fun n => bracket m u (tensor m 0 0 (expand q n).test v)) atTop
      (𝓝 (bracket m u (energySum m v))) := by
  have h₁ := out_limit hm hq (produce_rapid m hu hv)
  have h₂ := in_limit hm hq (remove_rapid m hu hv)
  have h₃ := mixed_limit hm hq (interchange_rapid m hu hv)
  have h := (((tendsto_const_nhds (x := (2:ℂ)⁻¹)).mul h₁).add
    ((tendsto_const_nhds (x := (2:ℂ)⁻¹)).mul h₂)).add h₃
  simpa only [bracket_tensor _ _ _ _ hu hv,bracket_energy m hu hv,mul_zero,zero_add] using! h

lemma empty_energy (m : ℝ) : energySum m vacuum = fun _ => 0 := by
  funext l
  apply emit_zero
  exact fun k r _ => mul_zero _

theorem empty_limit (hm : 0 < m) (hq : q.b 0 = 1) (hu : Good u) :
    Tendsto (fun n => bracket m u (tensor m 0 0 (expand q n).test vacuum)) atTop (𝓝 0) := by
  have h := charge_limit hm hq hu good_vacuum
  have he : bracket m u (fun _ => 0) = 0 := by
    simpa only [zero_mul] using! bracket_scale m u vacuum 0
  rwa [empty_energy,he] at h

end SpinGap.Pilot.Normalization
