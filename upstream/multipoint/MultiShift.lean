module

public import MultiState
public import TensorWightman.EuclideanShift

@[expose] public section

/-! Moving the entire configuration by a common space and time displacement. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Multi
export TensorWightman.QFT.Multi
  (mem_change translate_add translate_translate translate_zero positive_delta_shift)
namespace Simple
export TensorWightman.QFT.Multi.Simple (translate)
end Simple
namespace Upper
export TensorWightman.QFT.Multi.Upper (translate)
end Upper

end SpinGap.Pilot.Multi

namespace SpinGap.Pilot.Wightman.Multiplet
open Profile Tube
open Multi
open Fields (Args)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : Wightman.System d L} {n : ℕ}
    {Tag : Type} {r : Tag → ℕ} (M : Wightman.Multiplet W r)

variable (A : StressTensor W)

lemma heat_vacuum (s : ℝ) : A.input.R.U 0 s d.spectral.o.Ω = d.spectral.o.Ω := by
  rw [System.physical_heat]
  exact d.heat_vacuum s

theorem state_shift (hw : W.Fixed) (u : Fin n → Args r) {x : Points n}
    (hx : delta n x ∈ positive n) {s : ℝ} (hs : 0 ≤ s) (b : Space3) :
    M.state u (delta n (fun i => x i + (s,b))) =
    A.input.R.U 0 s (d.spectral.A.T (0,b) (M.state u (delta n x))) := by
  rw [System.physical_heat]
  exact TensorWightman.QFT.Wightman.Multiplet.state_shift M hw u hx hs b

theorem strict_shift (hw : W.Fixed) {F : Config r} {z : E} (h : M.StrictState F z)
    {s : ℝ} (hs : 0 ≤ s) (b : Space3) :
    M.StrictState (Multi.translate (s,b) F) (A.input.R.U 0 s (d.spectral.A.T (0,b) z)) := by
  rw [System.physical_heat]
  exact TensorWightman.QFT.Wightman.Multiplet.strict_shift M hw h hs b

/-- This moves even words with tied times by the original physical operators. -/
theorem os_shift (hw : W.Fixed) {F : Config r} (h : Upper F)
    {s : ℝ} (hs : 0 ≤ s) (b : Space3) :
    M.os (Multi.translate (s,b) F) = A.input.R.U 0 s (d.spectral.A.T (0,b) (M.os F)) := by
  rw [System.physical_heat]
  exact TensorWightman.QFT.Wightman.Multiplet.os_shift M hw h hs b

theorem os_time (hw : W.Fixed) {F : Config r} (h : Upper F)
    {s : ℝ} (hs : 0 ≤ s) :
    M.os (Multi.translate (s,0) F) = A.input.R.U 0 s (M.os F) := by
  rw [System.physical_heat]
  exact TensorWightman.QFT.Wightman.Multiplet.os_time M hw h hs

set_option linter.unusedSectionVars false in
include A in
/-- Keep the stress argument for the application interface. Spatial displacement
alone follows from the field system without any stress hypothesis. -/
theorem os_space (hw : W.Fixed) {F : Config r} (h : Upper F) (b : Space3) :
    M.os (Multi.translate (0,b) F) = d.spectral.A.T (0,b) (M.os F) :=
  TensorWightman.QFT.Wightman.Multiplet.os_space M hw h b

theorem os_shift_law (hw : W.Fixed) {F : Config r} (h : Upper F) (b : Space3) :
    A.input.R.Shift b (M.os F) (M.os (Multi.translate (0,b) F)) := by
  rw [M.os_space (A := A) hw h]
  exact System.shift_vector A b _

end SpinGap.Pilot.Wightman.Multiplet
