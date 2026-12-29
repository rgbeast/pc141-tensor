module

public import LocalityRapid

@[expose] public section

/-! Single-line matrix elements. Absolute integrability permits the
finite sum over the remaining particle number inside the integral. -/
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

lemma bracket_integral {U V : Space3 → Fock.State} {N : ℕ} (m : ℝ)
    (h : ∀ n, Rapid (Integrand U V n)) (hb : ∀ k l, N < List.length l → U k l = 0) :
    (∫ k, bracket m (U k) (V k) ∂σ m) = ∑' n, ∫ k, part m (U k) (V k) n ∂σ m := by
  simp_rw [fun p => parts m (hb p) (V p)]
  rw [integral_finsetSum _ (fun n _ => (part_rapid m (h n)).integrable (σ m))]
  symm
  apply tsum_eq_sum
  intro n hn
  rw [Finset.mem_range] at hn
  apply integral_eq_zero_of_ae
  filter_upwards with k
  exact part_null m (V k) (fun l hl => hb k l (by omega))

theorem bracket_emit (m : ℝ) (hu : Good u) (h : Fast A) :
    bracket m u (emit A) = ∫ k, bracket m (tailAt k u) (A k) ∂σ m := by
  obtain ⟨N,hN⟩ := hu.short
  have hr (n : ℕ) : Rapid (Integrand (fun k => tailAt k u) A n) :=
    (hu.quick.head n).conjugate.mul (h n)
  have hb (k : Space3) (l : Fock.Momenta) (hl : N < l.length) : tailAt k u l = 0 :=
    hN (k::l) (by simp; omega)
  rw [shift_sum m hu _ (emit_nil _),bracket_integral m hr hb]
  exact tsum_congr fun n => part_emit m n hu h

theorem bracket_absorb (m : ℝ) (hu : Good u) (h : Fast A) :
    bracket m u (Fock.absorb m A) = ∫ k, bracket m u (A k) ∂σ m := by
  obtain ⟨N,hN⟩ := hu.short
  have hr (n : ℕ) : Rapid (Integrand (fun _ => u) A n) := by
    have hh := (h n).times ((hu.quick n).conjugate.growth.comp continuous_snd norm_snd_le)
    change Rapid (fun z : Space3 × Tuple n => conj (u (List.ofFn z.2)) * A z.1 (List.ofFn z.2))
    simpa only [mul_comm (conj _)] using! hh
  rw [bracket_integral m hr (fun _ => hN)]
  apply tsum_congr
  intro n
  simp only [part,overlap_absorb m n hu.quick h,integral_div]

lemma bracket_create (m : ℝ) (ha : Rapid α) (hu : Good u) (hv : Good v) :
    bracket m u (create α v) = ∫ k, α k * bracket m (tailAt k u) v ∂σ m := by
  rw [create,bracket_emit m hu (create_fast ha hv.quick)]
  simp only [bracket_scale]

lemma bracket_destroy (m : ℝ) (ha : Growth α) (hu : Good u) (hv : Good v) :
    bracket m u (destroy m α v) = ∫ k, α k * bracket m u (tailAt k v) ∂σ m := by
  rw [destroy,bracket_absorb m hu (destroy_fast ha hv.quick)]
  simp only [bracket_scale]
  rfl

end SpinGap.Pilot.Locality
