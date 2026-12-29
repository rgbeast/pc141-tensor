module

public import LocalityLines

@[expose] public section

/-! Three rapid coefficients for a pair of external lines. They depend
only on the two states and can be used with any polynomially bounded vertex. -/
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

def produce (m : ℝ) (u v : Fock.State) (z : Pair) :=
  bracket m (tailAt z.2 (tailAt z.1 u)) v
def remove (m : ℝ) (u v : Fock.State) (z : Pair) :=
  bracket m u (tailAt z.2 (tailAt z.1 v))
def interchange (m : ℝ) (u v : Fock.State) (z : Pair) :=
  bracket m (tailAt z.1 u) (tailAt z.2 v)

lemma produce_rapid (m : ℝ) (hu : Good u) (hv : Good v) : Rapid (produce m u v) := by
  obtain ⟨N,hN⟩ := hu.short
  unfold produce
  apply bracket_rapid
  · intro n
    exact (head_pair hu.quick n).conjugate.times
      ((hv.quick n).growth.comp continuous_snd norm_snd_le)
  exact ⟨N,fun z l hl => hN (z.1::z.2::l) (by simp; omega)⟩

lemma remove_rapid (m : ℝ) (hu : Good u) (hv : Good v) : Rapid (remove m u v) := by
  unfold remove
  simpa only [produce,bracket_hermitian] using! (produce_rapid m hv hu).conjugate

lemma interchange_rapid (m : ℝ) (hu : Good u) (hv : Good v) : Rapid (interchange m u v) := by
  obtain ⟨N,hN⟩ := hu.short
  unfold interchange
  apply bracket_rapid
  · intro n
    let p (z : Pair × Tuple n) := ((z.1.1,z.2),(z.1.2,z.2))
    have hc : Continuous p :=
      (continuous_fst.fst.prodMk continuous_snd).prodMk (continuous_fst.snd.prodMk continuous_snd)
    have he (z : Pair × Tuple n) : ‖z‖ ≤ ‖p z‖ := by
      simp only [p,Prod.norm_def]
      exact max_le (max_le ((le_max_left _ _).trans (le_max_left _ _))
        ((le_max_left _ _).trans (le_max_right _ _))) ((le_max_right _ _).trans (le_max_left _ _))
    have h := compose ((hu.quick.head n).conjugate.tensor (hv.quick.head n)) hc he
    exact h
  exact ⟨N,fun z l hl => hN (z.1::l) (by simp; omega)⟩

lemma produce_swap (m : ℝ) (hu : Good u) (v : Fock.State) (k p : Space3) :
    produce m u v (k,p) = produce m u v (p,k) := by
  unfold produce
  exact congrArg (fun w => bracket m w v) (funext fun l => hu.symm (.swap p k l))

lemma remove_swap (m : ℝ) (u : Fock.State) (hv : Good v) (k p : Space3) :
    remove m u v (k,p) = remove m u v (p,k) := by
  unfold remove
  exact congrArg (bracket m u) (funext fun l => hv.symm (.swap p k l))

end SpinGap.Pilot.Locality
