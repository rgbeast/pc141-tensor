module

public import MultiGeometry

@[expose] public section

/-! The full time-channel hypothesis follows for every ordered word. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Wightman.Multiplet.Contains
open Profile Tube
open Multi
open Fields (Args turn)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : Wightman.System d L} {n : ℕ}
    {Tag : Type} {r : Tag → ℕ} {M : Multiplet W r} {A : StressTensor W} (J : M.Contains A)
open Operator
open Flux (Ix)

open StressTensor (Band bandMeasure band_integral)

theorem temporal_succ (hw : W.Fixed) (φ : Smear (n+1)) (u : Fin (n+1) → Args r) :
    J.Temporal φ u := by
  intro j
  have h := J.curl_admits u hw j.succ 0 0
  apply h.fourierData φ
  intro s hs X
  let B := J.curlBlocks u j.succ 0 0
  let f := blockAmplitude φ B s X
  change (∫ t : ℝ, (Flux.Window.η t : ℂ) *
    J.K (domainMeasure φ) (gapWord φ u) (density φ) s j.succ 0 0 (t,X)) = _
  rw [← band_integral (fun t => J.K (domainMeasure φ) (gapWord φ u)
    (density φ) s j.succ 0 0 (t,X)),← band_subtract φ f (h.amplitude_cont φ hs X)]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  dsimp only
  rw [J.time_profile φ u hw (by linarith : 2 ≤ s) (q := (t.val,X)) (band_bound t),subtract_scale]
  apply congrArg subtractVacuum
  funext b c
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro p
  exact (mul_assoc (Flux.Window.η t : ℂ) (twoWeights φ p)
    (B b c (atOrigin s p.1.val p.2.val (t.val,X)))).symm

lemma empty_value (M : Multiplet W r) (hw : W.Fixed) : M.evaluate 0 = 1 := by
  rw [← M.vacuum_eval hw TensorWightman.QFT.Wightman.Multiplet.upper_empty,M.os_empty hw]
  exact d.o.normalized

lemma empty_curl (hw : W.Fixed) (φ : Smear 0) (u : Fin 0 → Args r)
    {s : ℝ} {q : Four} (hs : 2 ≤ s) (hq : |q.1| < 1) (i j k : Ix) :
    J.K (domainMeasure φ) (gapWord φ u) (density φ) s i j k q = 0 := by
  obtain ⟨hc,he⟩ := J.profile_curl (domainMeasure φ) hw (word_moves φ u) (density_cont φ)
    (word_upper φ u) hs hq i j k
  let v (p : Window φ × Window φ) := conj (density φ p.1) * density φ p.2 *
    stressCurl (J.component (Multi.pair s 0 0)) i j k q
  rw [he]
  refine (signed_integral _ hc (fun _ _ => v) ?_).trans (by simp [subtractVacuum])
  intro b c p
  cases b <;> cases c <;>
    simp [flagPart,weights,coefficients,gapWord,pack_zero,factor,empty_value M hw,
      pairs,choices,Multi.slot,v]

lemma empty_middle (hw : W.Fixed) (φ : Smear 0) (u : Fin 0 → Args r) (j : Fin 3)
    {s : ℝ} (hs : 2 ≤ s) (X : Space3) :
    J.wordMiddle φ u j s X = 0 := by
  unfold wordMiddle middle
  rw [← band_integral (fun t => J.K (domainMeasure φ) (gapWord φ u)
    (density φ) s j.succ 0 0 (t,X))]
  apply integral_eq_zero_of_ae
  apply ae_of_all
  intro t
  dsimp only
  rw [J.empty_curl hw φ u hs (q := (t.val,X)) (band_bound t),mul_zero]
  rfl

/-- Empty words also fit the public interface. Both vacuum subtractions
are exact and all four blocks can be taken to be zero. -/
theorem temporal_empty (hw : W.Fixed) (φ : Smear 0) (u : Fin 0 → Args r) :
    J.Temporal φ u := by
  have hp : (fun _ : Fin 1 => unitTime) ∈ positive 1 := fun _ => zero_lt_one
  obtain ⟨ψ,_⟩ := Smear.small hp univ_mem
  intro j
  have h : Admits A.input.R d.o (0 : Multi.Blocks (0+1) (0+1)) := admits_zero
  apply h.fourierData ψ
  intro s hs X
  rw [J.empty_middle hw φ u j (by linarith : 2 ≤ s)]
  simp [blockAmplitude,subtractVacuum]

/-- All time-channel test and matrix identities follow from the
Wightman assumptions, without an additional Fourier representation hypothesis. -/
theorem temporal (hw : W.Fixed) (φ : Smear n) (u : Fin n → Args r) :
    J.Temporal φ u := by
  cases n with
  | zero => exact J.temporal_empty hw φ u
  | succ m => exact J.temporal_succ hw φ u

end SpinGap.Pilot.Wightman.Multiplet.Contains
