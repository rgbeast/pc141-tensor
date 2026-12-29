module

public import DynamicsWord
public import DynamicsFloor
public import DynamicsChar

@[expose] public section

/-! The finite particle expansion of each diagonal law as weighted
pushforwards. The empty sector contributes the vacuum atom. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Dynamics
open Profile Last Last.Bochner
open Shell Fock Reconstruction
open Corr (SpaceTest)
open Flux (Ix)
variable {n : ℕ} {u v : Fock.State} {A B : Fock.Kernel} {m : ℝ}
    {f g : SpaceTest} {c : Label} {l r : Words Label}

def law (m : ℝ) (u : Fock.State) (n : ℕ) : Measure H4 :=
  (Shell.weighted (sector m n) (fun z => u (List.ofFn z))).map (total m n)

lemma law_finite (m : ℝ) (hu : Quick u) (n : ℕ) : IsFiniteMeasure (law m u n) := by
  have := (hu n).finite (sector m n)
  unfold law
  infer_instance

lemma part_law (m : ℝ) (hu : Quick u) (n : ℕ) (x : H4) :
    part m u (move m x u) n = charFun (law m u n) x / n.factorial := by
  rw [law,weighted_char (hu n).cont (total_cont m n)]
  rfl

lemma diagonal_law (m : ℝ) (l : Words Label) :
    ∃ N : ℕ, ∀ x, (Fock.data m).coefficient l l x =
      ∑ n ∈ Finset.range (N+1), charFun (law m (Fock.vector m l) n) x / n.factorial := by
  obtain ⟨N,hN⟩ := bracket_finite m (vector_good m l).short
  refine ⟨N,fun x => ?_⟩
  rw [coefficient_eq,hN]
  exact Finset.sum_congr rfl fun n _ => part_law m (vector_good m l).quick n x

theorem diagonal_read (m : ℝ) (l : Words Label) :
    ∃ N : ℕ, ∀ f : Test, (∫ x, transform f x * (Fock.data m).coefficient l l (scale x)) =
      ∑ n ∈ Finset.range (N+1), (∫ p, f p ∂law m (Fock.vector m l) n) / n.factorial := by
  obtain ⟨N,hN⟩ := diagonal_law m l
  let ρ := law m (Fock.vector m l)
  have hρ (n) : IsFiniteMeasure (ρ n) := law_finite _ (vector_good m l).quick n
  refine ⟨N,fun f => ?_⟩
  have hi (n : ℕ) : Integrable (fun x => transform f x * charFun (ρ n) (scale x) / n.factorial) := by
    have := hρ n
    exact (char_integrable (ρ n) f).div_const _
  simp only [hN,Finset.mul_sum,← mul_div_assoc]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro n _
  have := hρ n
  rw [integral_div,read_char]

lemma avoids {S : Set H4} (hs : ∀ n (z : Tuple n), total m n z ∉ S) (l : Words Label) :
    SpectralZero ((Fock.data m).coefficient l l) S := by
  intro f _ ht
  obtain ⟨N,hN⟩ := diagonal_read m l
  rw [hN]
  apply Finset.sum_eq_zero
  intro n _
  rw [law,integral_map (total_cont m n).measurable.aemeasurable f.continuous.aestronglyMeasurable]
  suffices (fun z => f (total m n z)) = 0 by rw [this]; simp
  exact funext fun z => image_eq_zero_of_notMem_tsupport (fun h => hs n z (ht h))

theorem forward (hm : 0 < m) (l : Words Label) :
    SpectralZero ((Fock.data m).coefficient l l) futureSetᶜ :=
  avoids (m := m) (S := futureSetᶜ) (fun _ z hp => hp (total_future hm z)) l

end SpinGap.Pilot.Dynamics
