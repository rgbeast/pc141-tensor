module

public import MultiCorrelation

@[expose] public section

/-! Equation (1) and the sparse condition (1a) using only the centered Schwinger functions. -/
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


variable (φ : Smear n) (u : Fin n → Args r) (κ : ℂ)

abbrev WordCut (φ : Smear n) (u : Fin n → Args r) (s : ℝ) :=
  Flux.WardCut (locus (pairs (gapWord φ u) s))

def cutoff {s : ℝ} (hs : 2 ≤ s) : WordCut φ u s := by
  let S := region (word_upper φ u) (word_enclosed φ u).choose_spec.2 hs
  exact S.cut (lt_of_le_of_lt (le_max_left _ _) (lt_add_one _))
    (lt_of_le_of_lt (le_max_right _ _) (lt_add_one _))

def wordFlux (s : ℝ) (w : WordCut φ u s) :=
  J.flux (domainMeasure φ) (gapWord φ u) (density φ) s κ w

/-- Equation (1) uses the derivative of the actual centered correlation,
and the flux of the actual stress insertion at the same separation. -/
def equation (s : ℝ) : Prop :=
  ∀ w : WordCut φ u s, -deriv (M.correlation φ u) s = J.wordFlux φ u κ s w

/-- The absolute value allows arbitrary phase and word-dependent
subexponential losses along arbitrarily late separations. -/
def sparseEquation : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ s in atTop, ∀ w : WordCut φ u s,
    Real.exp (-(s*ε)) * ‖-deriv (M.correlation φ u) s‖ ≤ ‖J.wordFlux φ u κ s w‖

lemma unique_flux (hw : W.Fixed) {s : ℝ} (hs : 0 ≤ s) (a b : WordCut φ u s) :
    J.wordFlux φ u κ s a = J.wordFlux φ u κ s b :=
  J.flux_unique (domainMeasure φ) hw (word_moves φ u) (density_cont φ)
    (word_upper φ u) hs κ a b

theorem equation_at (hw : W.Fixed) {s : ℝ} (hs : 2 ≤ s) :
    J.equation φ u κ s ↔ J.FluxAt (domainMeasure φ) (gapWord φ u) (density φ) s κ
      (response d (W.average (M.label ∘ u) φ) s) := by
  unfold equation
  rw [M.minus_derivative A φ u hw hs]
  constructor
  · exact fun h => ⟨cutoff φ u hs,h _⟩
  · rintro ⟨w,hw'⟩ a
    exact hw'.trans (J.unique_flux φ u κ hw (by linarith) w a)

theorem equation_iff (hw : W.Fixed) :
    (∀ᶠ s in atTop, J.equation φ u κ s) ↔ J.Normalized φ u κ := by
  constructor <;> intro h <;> filter_upwards [h,eventually_ge_atTop (2:ℝ)] with s he hs
  · exact (J.equation_at φ u κ hw hs).mp he
  · exact (J.equation_at φ u κ hw hs).mpr he

theorem sparse_iff (hw : W.Fixed) :
    J.sparseEquation φ u κ ↔ J.Sparse φ u κ := by
  constructor
  · intro h ε hε
    apply ((h ε hε).and_eventually (eventually_ge_atTop (2:ℝ))).mono
    rintro s ⟨he,hs⟩
    let w := cutoff φ u hs
    refine ⟨J.wordFlux φ u κ s w,⟨w,rfl⟩,?_⟩
    rw [← M.minus_derivative A φ u hw hs]
    exact he w
  · intro h ε hε
    apply ((h ε hε).and_eventually (eventually_ge_atTop (2:ℝ))).mono
    rintro s ⟨⟨B,⟨w,rfl⟩,he⟩,hs⟩ a
    rw [M.minus_derivative A φ u hw hs,J.unique_flux φ u κ hw (by linarith) a w]
    exact he

lemma no_external (M : Multiplet W r) (hw : W.Fixed) (φ : Smear 0)
    (u : Fin 0 → Args r) (s : ℝ) (H : Config r) :
    M.profile (domainMeasure φ) s (gapWord φ u) (density φ) H = 0 := by
  let v (p : Window φ × Window φ) := conj (density φ p.1) * density φ p.2 *
    M.evaluate (Multi.pair s 0 0 + H)
  let f (p : Copies (Window φ)) := weights M (gapWord φ u) (density φ) p *
    M.evaluate (Multi.pair s (choices (gapWord φ u) p.1) (choices (gapWord φ u) p.2) + H)
  have ha (z : Window φ × Bool) : choices (gapWord φ u) z = 0 := by
    simp [choices,Multi.slot,gapWord,pack_zero]
  have hc : Continuous f := by
    simp only [f,ha]
    exact (weights_cont M hw (word_moves φ u) (density_cont φ) (word_upper φ u)).mul
      continuous_const
  refine (signed_integral (domainMeasure φ) hc (fun _ _ => v) ?_).trans (by simp [subtractVacuum])
  intro b c p
  cases b <;> cases c <;>
    simp [flagPart,f,weights,coefficients,gapWord,pack_zero,factor,empty_value M hw,
      choices,Multi.slot,v]

/-- The empty word imposes no translation normalization. -/
theorem empty_equation (hw : W.Fixed) (φ : Smear 0)
    (u : Fin 0 → Args r) (s : ℝ) : J.equation φ u κ s := by
  intro w
  have h : M.correlation φ u = fun _ => 0 := funext (fun t => no_external M hw φ u t 0)
  have he (i : Ix) : Flux.eval (w.grad i)
      (J.stress (domainMeasure φ) (gapWord φ u) (density φ) s 0 i) = 0 :=
    Flux.eval_zero _ (fun _ _ => no_external M hw φ u s _)
  simp [h,wordFlux,flux,he]

end SpinGap.Pilot.Wightman.Multiplet.Contains
