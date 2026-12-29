module

public import MultiBoundary
public import MultiCover
public import PilotGramWords
public import TensorWightman.Euclidean

@[expose] public section

/-! Agreement of tensor charts in arbitrary orders, derived from W0–W3. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Multi
export TensorWightman.QFT.Multi (gaps_as replace_head original_head)
end SpinGap.Pilot.Multi

namespace SpinGap.Pilot.Wightman.Multiplet
open TensorWightman.QFT.Wightman.Multiplet (atlas_exists schwinger)
open Profile Tube
open Multi
open Fields (Args turn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : Wightman.System d L} {n : ℕ}
    {Tag : Type} {r : Tag → ℕ} (M : Wightman.Multiplet W r)

/-- This includes parallel and opposite axes. Neither spacelike
separation nor agreement of the two permutations is assumed here. -/
theorem charts_agree (hw : W.Fixed) (u : Fin n → Args r) {A B : Tilt} (p q : Perm n)
    {x : Points n} (ha : A.chamber (x ∘ p)) (hb : B.chamber (x ∘ q)) :
    M.chart A (u ∘ p) (x ∘ p) = M.chart B (u ∘ q) (x ∘ q) :=
  TensorWightman.QFT.Wightman.Multiplet.charts_agree M hw u p q ha hb

theorem schwinger_analytic (hw : W.Fixed) (u : Fin n → Args r) :
    AnalyticOnNhd ℝ (M.schwinger u) {x | Injective x} :=
  TensorWightman.QFT.Wightman.Multiplet.schwinger_analytic M hw u

end SpinGap.Pilot.Wightman.Multiplet
