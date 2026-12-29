module

public import LimitsMain
public import ScalarPair

@[expose] public section

/-! Mass-shell coordinates for the positive Euclidean Fourier pairing.
The spatial entries k are covariant components. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Shell
open Profile Last Last.Bochner
open Spectrum Pairing FreeScalar
open Flux (Ix)
open Polarization (mass2 mass2_eq)
variable {m b : ℝ}

def point (m : ℝ) (k : Space3) : H4 := WithLp.toLp 2 ![k.1,k.2.1,k.2.2,energy m k]
def two (m : ℝ) (x : Pair) := point m x.1 + point m x.2

lemma point_cont (m : ℝ) : Continuous (point m) :=
  pos.continuous.comp ((energy_cont m).prodMk continuous_id)

lemma two_cont (m : ℝ) : Continuous (two m) :=
  ((point_cont m).comp continuous_fst).add ((point_cont m).comp continuous_snd)

@[simp] lemma point_time (m : ℝ) (k : Space3) : point m k 3 = energy m k := rfl
@[simp] lemma two_time (m : ℝ) (x : Pair) : two m x 3 = sumE m x := rfl

lemma lower_point (m : ℝ) (k : Space3) : KL.lower (mom (point m k)) = line m k := by
  ext i
  fin_cases i <;> simp [KL.lower,mom,point,line]

lemma lower_two (m : ℝ) (x : Pair) : KL.lower (mom (two m x)) = total m x := by
  ext i
  fin_cases i <;> simp [KL.lower,mom,two,point,total,line]

lemma square_point (m : ℝ) (k : Space3) : Last.square (point m k) = m^2 := by
  rw [Last.square,magnitude,point_time,energy_sq]
  simp [point,Spectrum.sq,dot]

lemma square_two (m : ℝ) (x : Pair) : Last.square (two m x) = mass2 (total m x) := by
  rw [Last.square,magnitude,mass2_eq]
  simp [two,point,total,line]
  ring

lemma pair_floor (hm : 0 < m) (x : Pair) : (2*m)^2 ≤ Last.square (two m x) := by
  rw [square_two]
  have he := invariant_floor m x
  have hp := Real.sqrt_pos.mp ((mul_pos two_pos hm).trans_le he)
  exact (pow_le_pow_left₀ (by positivity) he 2).trans_eq (Real.sq_sqrt hp.le)

lemma point_future (m : ℝ) (k : Space3) : point m k ∈ futureSet :=
  (mem_future _).mpr ⟨Real.sqrt_nonneg _,(square_point m k).symm ▸ _root_.sq_nonneg m⟩

lemma two_future (hm : 0 < m) (x : Pair) : two m x ∈ futureSet :=
  (mem_future _).mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
    (_root_.sq_nonneg _).trans (pair_floor hm _)⟩

lemma energy_zero (hm : 0 < m) : energy m 0 = m := by
  simp [FreeScalar.energy,Spectrum.sq,dot,Real.sqrt_sq hm.le]

end SpinGap.Pilot.Shell
