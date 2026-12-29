module

public import FockState

@[expose] public section

/-! Splitting an arbitrary line out of the product measure.
This is the change of variables used by creation and its adjoint. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Fock
open Profile Last Last.Bochner
open Shell
variable {n : ℕ} {u v : State} {A B : Kernel} {m : ℝ}

abbrev σ (m : ℝ) := Shell.shell m
abbrev sector (m : ℝ) (n : ℕ) : Measure (Tuple n) :=
  Measure.pi (fun _ : Fin n => σ m)

lemma split_measure (m : ℝ) (i : Fin (n+1)) :
    MeasurePreserving (extract i) (sector m (n+1)) ((σ m).prod (sector m n)) :=
  measurePreserving_piFinSuccAbove (fun _ => σ m) i

lemma integral_extract (m : ℝ) (i : Fin (n+1)) (F : Space3 × Tuple n → ℂ) :
    (∫ x, F (extract i x) ∂sector m (n+1)) = ∫ z, F z ∂(σ m).prod (sector m n) :=
  (measurePreserving_piFinSuccAbove (fun _ => σ m) i).integral_comp' F

instance sector_growth (m : ℝ) (n : ℕ) : (sector m n).HasTemperateGrowth := by
  induction n with
  | zero =>
    have : IsFiniteMeasure (sector m 0) :=
      ⟨by rw [sector,Measure.pi_univ]; simp⟩
    infer_instance
  | succ n ih =>
    have := prod_growth (σ m) (sector m n)
    obtain ⟨k,hk⟩ := Measure.HasTemperateGrowth.exists_integrable (μ := (σ m).prod (sector m n))
    refine ⟨⟨k,?_⟩⟩
    have hi := ((split_measure m (0 : Fin (n+1))).integrable_comp hk.1).mpr hk
    have he (x : Tuple (n+1)) : ‖extract 0 x‖ = ‖x‖ :=
      le_antisymm (extract_le _ _) (le_extract _ _)
    simpa only [comp_def,he] using! hi

instance lifted_growth (m : ℝ) (n : ℕ) : ((σ m).prod (sector m n)).HasTemperateGrowth :=
  prod_growth _ _

def average (m : ℝ) (n : ℕ) (u : State) := ∫ x, u (List.ofFn x) ∂sector m n

lemma average_zero (m : ℝ) (u : State) : average m 0 u = u [] := by
  simp [average,sector,integral_const,Measure.real_def]

lemma average_cons (m : ℝ) (n : ℕ) (u : State) :
    average m (n+1) u = ∫ z, u (z.1 :: List.ofFn z.2) ∂(σ m).prod (sector m n) := by
  rw [← integral_extract m 0]
  simp only [average,List.ofFn_succ,extract,Fin.zero_succAbove]

lemma average_step (m : ℝ) (n : ℕ) (hu : Quick u) :
    average m (n+1) u = ∫ k, average m n (fun l => u (k::l)) ∂σ m := by
  rw [average_cons]
  exact integral_prod _ ((hu.head n).integrable ((σ m).prod (sector m n)))

lemma average_emit (m : ℝ) (n : ℕ) (h : Fast A) :
    average m (n+1) (emit A) = (n+1 : ℂ) *
      (∫ z, A z.1 (List.ofFn z.2) ∂(σ m).prod (sector m n)) := by
  simp only [average,emit_tuple]
  have hi (i : Fin (n+1)) : Integrable (fun x : Tuple (n+1) =>
      A (x i) (List.ofFn (extract i x).2)) (sector m (n+1)) :=
    (compose (h n) (extract_cont i) (le_extract i)).integrable _
  rw [integral_finsetSum _ (fun i _ => hi i)]
  have he (i : Fin (n+1)) : (∫ x, A (x i) (List.ofFn (extract i x).2) ∂sector m (n+1)) =
      ∫ z, A z.1 (List.ofFn z.2) ∂(σ m).prod (sector m n) :=
    integral_extract m i (fun z => A z.1 (List.ofFn z.2))
  simp [he,nsmul_eq_mul]

end SpinGap.Pilot.Fock
