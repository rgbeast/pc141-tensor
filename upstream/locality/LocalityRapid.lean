module

public import CausalMain

@[expose] public section

/-! Rapid decrease of matrix elements in the unsummed external lines.
Only finitely many spectator sectors contribute. -/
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

variable {X : Type} [NormedAddCommGroup X] {U V : X → Fock.State}

def Integrand (U V : X → Fock.State) (n : ℕ) (z : X × Tuple n) :=
  conj (U z.1 (List.ofFn z.2)) * V z.1 (List.ofFn z.2)

lemma part_rapid (m : ℝ) (h : Rapid (Integrand U V n)) :
    Rapid (fun p => part m (U p) (V p) n) := by
  have hp := (integrate (rapid_swap h) (sector m n)).times
    (Growth.const (↑(n.factorial) : ℂ)⁻¹)
  simpa only [part,Fock.overlap,Fock.average,div_eq_mul_inv,Integrand] using! hp

lemma parts {N : ℕ} (m : ℝ) (h : ∀ l : Fock.Momenta, N < l.length → u l = 0)
    (v : Fock.State) :
    bracket m u v = ∑ n ∈ Finset.range (N+1), part m u v n := by
  apply tsum_eq_sum
  intro n hn
  rw [Finset.mem_range] at hn
  exact part_null m v (fun l hl => h l (by omega))

theorem bracket_rapid (m : ℝ)
    (h : ∀ n, Rapid (Integrand U V n))
    (hb : ∃ N : ℕ, ∀ x l, N < List.length l → U x l = 0) :
    Rapid (fun p => bracket m (U p) (V p)) := by
  obtain ⟨N,hN⟩ := hb
  simp_rw [fun p => parts m (hN p) (V p)]
  exact rapid_sum _ (fun i => part_rapid m (h i))

lemma head_pair (hu : Quick u) (n : ℕ) :
    Rapid (fun z : Pair × Tuple n => u (z.1.1::z.1.2::List.ofFn z.2)) := by
  have hc : Continuous (fun z : Pair × Tuple n => (z.1.2,(z.1.1,z.2))) :=
    continuous_fst.snd.prodMk (continuous_fst.fst.prodMk continuous_snd)
  have he (z : Pair × Tuple n) : ‖z‖ ≤ ‖(z.1.2,(z.1.1,z.2))‖ := by
    simp only [Prod.norm_def]
    exact max_le (max_le ((le_max_left _ _).trans (le_max_right _ _)) (le_max_left _ _))
      ((le_max_right _ _).trans (le_max_right _ _))
  have h := compose (two_in hu n) hc he
  exact h

end SpinGap.Pilot.Locality
