module

public import ShellGrowth
public import ShellResponse

@[expose] public section

/-! The total on-shell energy controls the two independent spatial
momenta. Thus every Schwartz pulse restricts to a rapidly decreasing amplitude. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Shell
open Profile Last Last.Bochner
open Spectrum Pairing FreeScalar
open Flux (Ix)
open Polarization (mass2 mass2_eq)
variable {m b : ℝ}

open Wightman Reeh
open Corr (SpaceTest)

lemma energy_pos (m : ℝ) (k : Space3) : 0 ≤ energy m k := Real.sqrt_nonneg _

lemma norm_energy (m : ℝ) (k : Space3) : ‖k‖ ≤ energy m k := by
  rw [Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs]
  have h := energy_sq m k
  simp only [Spectrum.sq,dot] at h
  have hp := energy_pos m k
  rw [max_le_iff,max_le_iff]
  refine ⟨?_,?_,?_⟩ <;> rw [abs_le] <;> constructor <;>
    nlinarith [_root_.sq_nonneg m,_root_.sq_nonneg k.1,_root_.sq_nonneg k.2.1,
      _root_.sq_nonneg k.2.2]

lemma energy_upper (m : ℝ) (k : Space3) : energy m k ≤ |m| + 3*‖k‖ := by
  have h := energy_sq m k
  simp only [Spectrum.sq,dot] at h
  have hl : ∀ z : ℝ, ‖z‖ ≤ ‖k‖ → z*z ≤ ‖k‖^2 := fun z hz => by
    simpa [Real.norm_eq_abs,sq_abs,pow_two] using! pow_le_pow_left₀ (norm_nonneg _) hz 2
  nlinarith [hl _ (norm_fst_le k), hl _ ((norm_fst_le k.2).trans (norm_snd_le k)),
    hl _ ((norm_snd_le k.2).trans (norm_snd_le k)),sq_abs m,abs_nonneg m,
    norm_nonneg k,mul_nonneg (abs_nonneg m) (norm_nonneg k)]

theorem restricted {X : Type} [NormedAddCommGroup X] {a : X → H4}
    (ha : Continuous a) (he : ∀ x, ‖x‖ ≤ a x 3) (f : SpaceTest) :
    Rapid (fun x => response (a x) f) := by
  obtain ⟨g,rfl⟩ := TensorWightman.QFT.Wightman.System.onto f
  simp_rw [response_smear]
  apply (Rapid.of_schwartz g).pull (mom.continuous.comp ha) zero_le_one
  intro x
  rw [one_mul]
  exact add_le_add_right ((he x).trans ((le_abs_self (a x 3)).trans (norm_fst_le (mom (a x))))) _

theorem point_rapid (m : ℝ) (f : SpaceTest) :
    Rapid (fun k => response (point m k) f) := restricted (point_cont m) (norm_energy m) f

theorem two_rapid (m : ℝ) (f : SpaceTest) :
    Rapid (fun x => response (two m x) f) := by
  apply restricted (two_cont m) _ f
  intro x
  rw [Prod.norm_def,two_time,sumE]
  exact max_le ((norm_energy m x.1).trans (le_add_of_nonneg_right (energy_pos _ _)))
    ((norm_energy m x.2).trans (le_add_of_nonneg_left (energy_pos _ _)))

lemma line_upper (m : ℝ) (i : Ix) (k : Space3) : ‖line m k i‖ ≤ energy m k := by
  fin_cases i
  · exact le_of_eq (Real.norm_of_nonneg (energy_pos m k))
  · exact (norm_fst_le k).trans (norm_energy m k)
  · exact ((norm_fst_le k.2).trans (norm_snd_le k)).trans (norm_energy m k)
  · exact ((norm_snd_le k.2).trans (norm_snd_le k)).trans (norm_energy m k)

lemma line_growth (m : ℝ) (i : Ix) : Growth (fun k => (line m k i : ℂ)) := by
  refine ⟨?_,1,|m|+3,by positivity,fun k => ?_⟩
  · fin_cases i <;> simp [line] <;> have := energy_cont m <;> fun_prop
  rw [Complex.norm_real,pow_one,size]
  exact (line_upper m i k).trans ((energy_upper m k).trans (by
    nlinarith [mul_nonneg (abs_nonneg m) (norm_nonneg k)]))

lemma vertex_growth (m : ℝ) (i j : Ix) :
    Growth (fun x : Pair => vertex m x.1 x.2 i j) := by
  let l (a : Ix) := (line_growth m a).comp (continuous_fst (Y := Space3)) norm_fst_le
  let r (a : Ix) := (line_growth m a).comp (continuous_snd (X := Space3)) norm_snd_le
  have d := ((l 1).mul (r 1)).add ((l 2).mul (r 2))
  have h := ((l 0).mul (r 0)).sub (d.add ((l 3).mul (r 3)))
  simp only [vertex,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_add]
  apply Growth.sub _ ((r i).mul (l j))
  apply Growth.sub _ ((l i).mul (r j))
  apply Growth.mul (Growth.const _)
  apply Growth.add _ (Growth.const _)
  simp only [FreeScalar.product,dot,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul]
  exact h

end SpinGap.Pilot.Shell
