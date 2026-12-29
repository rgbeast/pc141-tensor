module

public import ShellForms

@[expose] public section

/-! From a pointwise identity of mode functions to a vanishing
vacuum norm of the corresponding finite field combination. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Shell
open Profile Last Last.Bochner
open Spectrum Pairing FreeScalar
open Flux (Ix)
open Polarization (mass2 mass2_eq)
variable {m b : ℝ}
open Reconstruction Wightman Wightman.FieldsOn
open Reeh Criterion Reconstruction.Functionals
open Corr (SpaceTest)
variable {L : Type} [AddCommGroup L] [Module ℂ L] {W : Functionals L}
    {R : Labels L} {T : Ix → Ix → L} {p : Words L} {J : Finset L}
    {Tag : Type} {rank : Tag → ℕ}
variable {B : L} {f g : SpaceTest} {i j : Ix}

variable {I X : Type} [Fintype I] [NormedAddCommGroup X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] {μ : Measure X} [μ.HasTemperateGrowth]
    {u : X → ℂ} {v : I → X → ℂ} {c : I → ℂ} {l : I → Words L}

lemma vanish_column (hu : Rapid u) (hv : ∀ i, Rapid (v i))
    (hz : ∀ x, ∑ i, c i * v i x = 0) :
    ∑ i, c i * gram μ u (v i) = 0 := by
  simp only [gram,← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ => (hu.cross (hv i) μ).const_mul (c i))]
  apply integral_eq_zero_of_ae
  filter_upwards with x
  simp only [mul_left_comm _ (conj (u x)),← Finset.mul_sum,hz,mul_zero,Pi.zero_apply]

theorem null_combination (hv : ∀ i, Rapid (v i))
    (h : ∀ i j, W.kernel (l i) (l j) = gram μ (v i) (v j))
    (hz : ∀ x, ∑ i, c i * v i x = 0) : squareTest W l c = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  apply mul_eq_zero_of_right _
  unfold TensorWightman.QFT.Reconstruction.Functionals.kernel at h
  simp only [Reeh.matrix,List.append_nil,h]
  exact vanish_column (hv i) hv hz

theorem TensorForm.symmetric (t : TensorForm W m T) (hm : 0 < m)
    (f : SpaceTest) (i j : Ix) : symmetry W T f i j := by
  let u : Fin 2 → Ix := ![i,j]
  let v : Fin 2 → Ix := ![j,i]
  apply null_combination (μ := (shell m).prod (shell m))
    (fun a => mode_rapid m (u a) (v a) f)
  · intro a b
    fin_cases a <;> fin_cases b <;> exact t _ _ _ _ _ _
  intro x
  have he : vertex m x.1 x.2 i j = vertex m x.1 x.2 j i :=
    (vertex_physical hm x).symmetry i j
  simp [Fin.sum_univ_two,u,v,vertexMode,he]

lemma mode_conserved (m : ℝ) (j : Ix) (f : SpaceTest) (x : Pair) :
    ∑ i, (Polarization.sign i : ℂ) * vertexMode m i j (partialLast i f) x = 0 := by
  have he := vertex_conserved m x j
  unfold Polarization.trans at he
  apply Eq.trans _ (show -Complex.I * response (two m x) f *
      (↑(Real.sqrt 2) : ℂ)⁻¹ * _ = 0 from congrArg (fun z => -Complex.I *
        response (two m x) f * (↑(Real.sqrt 2) : ℂ)⁻¹ * z) he |>.trans (mul_zero _))
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [vertexMode,response_partial,lower_two]
  ring

theorem TensorForm.conserved (t : TensorForm W m T) (f : SpaceTest) (j : Ix) :
    divergence W T f j := by
  apply null_combination (μ := (shell m).prod (shell m))
    (fun i => mode_rapid m i j (partialLast i f))
  · exact fun i k => t _ _ _ _ _ _
  exact mode_conserved m j f

end SpinGap.Pilot.Shell
