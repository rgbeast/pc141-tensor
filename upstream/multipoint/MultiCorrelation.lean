module

public import MultiTemporal

@[expose] public section

/-! The original centered Schwinger correlation and its derivative. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Wightman.Multiplet
open Profile Tube
open Multi
open Fields (Args turn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : Wightman.System d L} {n : ℕ}
    {Tag : Type} {r : Tag → ℕ} (M : Wightman.Multiplet W r)

open Diagonal
variable (A : StressTensor W)

lemma centered_heat (u : E) (s : ℝ) :
    ⟪d.o.Q u,A.input.R.U 0 s (d.o.Q u)⟫_ℂ =
    ⟪u,A.input.R.U 0 s u⟫_ℂ - ⟪u,d.o.P u⟫_ℂ := by
  let B := A.input.R.U 0 s
  have he : d.o.P (B (d.o.Q u)) = d.o.P (d.o.Q u) :=
    congrArg (fun T : Operator.Op E => T (d.o.Q u))
      (Resolution.project_heat A.input.vacuum.unique s)
  have ht : d.o.Q (B (d.o.Q u)) = B (d.o.Q u) := by
    change B (d.o.Q u) - d.o.P (B (d.o.Q u)) = _
    rw [he,d.o.project,d.o.orthogonal,zero_smul,sub_zero]
  rw [Vacuum.State.q_symmetric d.o,ht]
  change ⟪u,A.input.R.U 0 s (d.o.Q u)⟫_ℂ = _
  rw [← Resolution.centered_apply (o := d.o) A.input.vacuum.unique,Resolution.centered,
    sub_apply,inner_sub_right]

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y] (μ : Measure Y) [IsFiniteMeasure μ]
    {P : Y → Config r} {c : Y → ℂ} {s : ℝ}

lemma inner_heat_average {f : Y → E} (hf : Continuous f) (T : Operator.Op E) :
    ⟪∫ y, f y ∂μ,T (∫ y, f y ∂μ)⟫_ℂ =
      ∫ p : Y × Y, ⟪f p.1,T (f p.2)⟫_ℂ ∂μ.prod μ := by
  have hc : Continuous (fun p : Y × Y => ⟪f p.1,T (f p.2)⟫_ℂ) :=
    (hf.comp continuous_fst).inner (T.continuous.comp (hf.comp continuous_snd))
  rw [← T.integral_comp_comm (compact_int μ hf),inner_avg_avg (g := fun y => T (f y)) μ hf (T.continuous.comp hf),
    integral_prod _ (compact_int _ hc)]

lemma profile_empty (hw : W.Fixed) (h : Moving P) (hc : Continuous c)
    (hp : ∀ y, Upper (P y)) (hs : 0 ≤ s) :
    M.profile μ s P c 0 =
      ⟪d.o.Q (M.superpose μ P c),A.input.R.U 0 s (d.o.Q (M.superpose μ P c))⟫_ℂ := by
  let g := choices P
  let a := M.coefficients P c
  have hg (x : Y × Bool) : Upper (g x) := Upper.slot (hp x.1) x.2
  have hf : Continuous (fun x => a x • M.os (g x)) :=
    (M.coefficients_cont hw h hc (fun y => (hp y).1)).smul (M.moving_os hw h.choices hg)
  rw [← M.center_avg μ hw h hc hp,superpose,inner_heat_average _ hf]
  apply integral_congr_ae
  filter_upwards with p
  simp only [add_zero,Multi.pair,_root_.map_smul,inner_smul_left,inner_smul_right]
  erw [M.delay_read A hw (hg p.1) (hg p.2) hs]
  dsimp only [a,g]
  ring

def correlation (φ : Smear n) (u : Fin n → Args r) (s : ℝ) : ℂ :=
  M.profile (domainMeasure φ) s (gapWord φ u) (density φ) 0

variable (φ : Smear n) (u : Fin n → Args r)

/-- The uninserted Schwinger correlation has independent centering
on the two words. -/
theorem correlation_heat (hw : W.Fixed) (hs : 0 ≤ s) :
    M.correlation φ u s =
      ⟪d.o.Q (W.average (M.label ∘ u) φ),
        A.input.R.U 0 s (d.o.Q (W.average (M.label ∘ u) φ))⟫_ℂ := by
  rw [correlation,M.profile_empty A _ hw (word_moves φ u) (density_cont φ) (word_upper φ u) hs,
    M.avg_word φ u hw]

include A in
theorem correlation_derivative (hw : W.Fixed) (hs : 2 ≤ s) :
    HasDerivAt (M.correlation φ u) (-response d (W.average (M.label ∘ u) φ) s) s := by
  let ψ := W.average (M.label ∘ u) φ
  apply ((A.original_response ψ hs).sub_const ⟪ψ,d.o.P ψ⟫_ℂ).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (by linarith : 0 < s)] with t ht
  exact (M.correlation_heat A φ u hw ht.le).trans (centered_heat A ψ t)

include A in
theorem minus_derivative (hw : W.Fixed) (hs : 2 ≤ s) :
    -deriv (M.correlation φ u) s = response d (W.average (M.label ∘ u) φ) s := by
  rw [(M.correlation_derivative A φ u hw hs).deriv,neg_neg]

end SpinGap.Pilot.Wightman.Multiplet
