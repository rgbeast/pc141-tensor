module

public import PilotFactor
public import TensorWightman.EuclideanShift
public import TensorWightman.Polarization

@[expose] public section

/-! Euclidean time and spatial translations of an arbitrary ordered
word are the heat and translation operators of the original system. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Wightman.System
open TensorWightman.QFT.Wightman.System (prepend)
open Profile Tube
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : System d L} {n : ℕ}

open Diagonal (Resolution)
open Diagonal.Resolution (heat_ok)

def heatOp (d : Last.Data E) (s : ℝ) :=
  (Null.F d.spectral).mult (Resolution.heat 0 s)

/-- Both choices of spectral multiplier act on the same cyclic family.
At energy floor zero their clipped exponential factors agree for every real
parameter, including the constant continuation on negative times. -/
theorem heatOp_eq_heat (d : Last.Data E) (s : ℝ) : heatOp d s = d.heat s := by
  let F := Null.F d.spectral
  change F.mult (Resolution.heat 0 s) = _
  apply ContinuousLinearMap.ext
  intro u
  apply F.inject
  have ht : ∀ᵐ z ∂F.measure,
      F.ψ (d.heat s u) z = (Resolution.heat 0 s (F.energy z) : ℂ) * F.ψ u z :=
    d.heat_eval s u
  filter_upwards [F.eval (Resolution.heat 0 s) (heat_ok le_rfl s) u, ht] with z ha hb
  rw [ha,Complex.real_smul,hb]

/-- The original translations and their bounded imaginary time continuation.
Only the first gap is moved. -/
theorem shift (hw : W.Fixed) (i : Fin (n+1) → L)
    {x : Four} {y : Points n} (hx : 0 < x.1) (hy : y ∈ positive n)
    {s : ℝ} (hs : 0 ≤ s) (b : Space3) :
    W.point i (prepend (x + (s,b)) y) =
      heatOp d s (d.spectral.A.T (0,b) (W.point i (prepend x y))) := by
  rw [heatOp_eq_heat]
  exact TensorWightman.QFT.Wightman.System.shift hw i hx hy hs b

variable (A : StressTensor W)

/-- The physical resolution in PC-141 uses the same imaginary-time operator
at floor zero. This statement needs no hypothesis on the spin threshold. -/
theorem physical_heat (s : ℝ) : A.input.R.U 0 s = d.heat s :=
  heatOp_eq_heat d s

theorem time_shift (hw : W.Fixed) (i : Fin (n+1) → L)
    {x : Four} {y : Points n} (hx : 0 < x.1) (hy : y ∈ positive n)
    {s : ℝ} (hs : 0 ≤ s) :
    W.point i (prepend (x + (s,0)) y) =
      A.input.R.U 0 s (W.point i (prepend x y)) := by
  rw [shift hw i hx hy hs,show ((0,0) : Four) = 0 from rfl,d.spectral.A.at_zero]
  rfl

theorem shift_vector (b : Space3) (u : E) :
    A.input.R.Shift b u (d.spectral.A.T (0,b) u) := by
  filter_upwards [A.input.diagonal (0,b) u] with x h
  rw [h]
  simp only [Resolution.phase,character,mink,zero_mul,zero_sub]
  rw [dot_swap]

theorem spatial_shift (hw : W.Fixed) (i : Fin (n+1) → L)
    {x : Four} {y : Points n} (hx : 0 < x.1) (hy : y ∈ positive n) (b : Space3) :
    A.input.R.Shift b (W.point i (prepend x y)) (W.point i (prepend (x + (0,b)) y)) := by
  rw [shift hw i hx hy le_rfl,
    show heatOp d 0 = A.input.R.U 0 0 from rfl,A.input.R.init le_rfl]
  exact shift_vector A b _

end SpinGap.Pilot.Wightman.System
