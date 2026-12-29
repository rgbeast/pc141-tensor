module

public import LocalityCoefficients

@[expose] public section

/-! The pairing of a rapid two-line coefficient with a continuous
polynomially bounded symbol. The tensor kernels satisfy this bound. -/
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

abbrev pairs (m : ℝ) := (σ m).prod (σ m)

def weigh (m : ℝ) (B K : Pair → ℂ) := ∫ z, B z * K z ∂pairs m

lemma weigh_eq (m : ℝ) (hB : Rapid B) (hK : Growth K) :
    weigh m B K = ∫ k, ∫ p, K (k,p) * B (k,p) ∂σ m ∂σ m := by
  rw [weigh,integral_prod _ ((hB.times hK).integrable (pairs m))]
  simp only [mul_comm (B _)]

lemma weigh_swap (m : ℝ) (B K : Pair → ℂ) :
    weigh m (fun z => B z.swap) (fun z => K z.swap) = weigh m B K :=
  integral_prod_swap (fun z => B z * K z)

lemma weigh_add (m : ℝ) (hB : Rapid B) (hK : Growth K) (hC : Growth C) :
    weigh m B (fun z => K z + C z) = weigh m B K + weigh m B C := by
  simp only [weigh,mul_add]
  exact integral_add ((hB.times hK).integrable _) ((hB.times hC).integrable _)

lemma weigh_sub (m : ℝ) (hB : Rapid B) (hK : Growth K) (hC : Growth C) :
    weigh m B (fun z => K z - C z) = weigh m B K - weigh m B C := by
  simp only [weigh,mul_sub]
  exact integral_sub ((hB.times hK).integrable _) ((hB.times hC).integrable _)

lemma weigh_scale (m : ℝ) (B K : Pair → ℂ) (c : ℂ) :
    weigh m B (fun z => c * K z) = c * weigh m B K := by
  simp only [weigh,mul_left_comm _ c,integral_const_mul]

lemma row_growth (h : Growth K) (k : Space3) : Growth (Fock.row K k) := by
  obtain ⟨n,c,hc,he⟩ := h.bound
  have hp := size_pos k
  refine ⟨h.cont.comp (continuous_const.prodMk continuous_id),n,c * Shell.size k^n,
    by positivity,fun p => (he (k,p)).trans ?_⟩
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (size_pos _).le (size_prod k p) n) hc

lemma response_growth {q : Pair → H4} (hq : Continuous q) (f : SpaceTest) :
    Growth (fun z => response (q z) f) := by
  refine ⟨(response_continuous f).comp hq,0,(∫ x, ‖f x‖),integral_nonneg (fun x => norm_nonneg (f x)),?_⟩
  intro z
  rw [pow_zero,mul_one]
  exact response_bound _ _

lemma scatter_growth (m : ℝ) (i j : Ix) (f : SpaceTest) : Growth (scatter m i j f) :=
  (response_growth (transfer_cont m) f).mul (crossing_growth _ _ _)

end SpinGap.Pilot.Locality
