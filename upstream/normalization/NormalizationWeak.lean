module

public import NormalizationSlice

@[expose] public section

/-! Weak convergence to the zero spatial transfer surface for any
rapid density and any of the three shell charts. -/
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

variable (c : Chart L)

theorem Chart.limit (hm : 0 < m) (hq : q.b 0 = 1) (hB : Rapid B) :
    Tendsto (fun n => ∫ z, B z * response (L z) (expand q n).test ∂pairs m) atTop
      (𝓝 (∫ k, constant * slice m q L B k (c.solve k 0) ∂σ m)) := by
  obtain ⟨M,hM,h⟩ := c.average_majorant hm q hB
  have he (n : ℕ) : (∫ z, B z * response (L z) (expand q n).test ∂pairs m) =
      ∫ k, average m (expand q n) L B k ∂σ m :=
    integral_prod _ ((hB.times (response_growth c.cont _)).integrable (pairs m))
  simp_rw [he]
  exact tendsto_integral_of_dominated_convergence M
    (fun n => (c.average_cont m q n hB).aestronglyMeasurable) hM
    (fun n => ae_of_all _ (h n)) (ae_of_all _ (c.average_limit hm hq hB))

theorem Chart.vertex_limit (hm : 0 < m) (hq : q.b 0 = 1) (hB : Rapid B) (hK : Growth K) :
    Tendsto (fun n => weigh m B (fun z => response (L z) (expand q n).test * K z)) atTop
      (𝓝 (∫ k, (2 * ↑(energy m (c.solve k 0)) : ℂ)⁻¹ *
        (B (k,c.solve k 0) * K (k,c.solve k 0)) * time q (L (k,c.solve k 0) 3) ∂σ m)) := by
  have h := c.limit hm hq (hB.times hK)
  have he (k : Space3) : constant * slice m q L (fun z => B z * K z) k (c.solve k 0) =
      (2 * ↑(energy m (c.solve k 0)) : ℂ)⁻¹ *
        (B (k,c.solve k 0) * K (k,c.solve k 0)) * time q (L (k,c.solve k 0) 3) := by
    rw [slice,← mul_assoc,← mul_assoc,constant_weight hm]
  simp only [he] at h
  apply h.congr'
  filter_upwards with n
  apply integral_congr_ae
  filter_upwards with z
  ring

end SpinGap.Pilot.Normalization
