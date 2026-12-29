module

public import MultiRegion
public import PilotOrdered

@[expose] public section

/-! Compact flux as a single normalization of the constructed stress insertion. -/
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

variable {Y : Type} [TopologicalSpace Y] {P : Y → Config r} {c : Y → ℂ} {s R : ℝ}

def weights (M : Multiplet W r) (P : Y → Config r) (c : Y → ℂ) (p : Copies Y) :=
  conj (M.coefficients P c p.1) * M.coefficients P c p.2

lemma weights_cont (M : Multiplet W r) (hw : W.Fixed) (h : Moving P)
    (hc : Continuous c) (hp : ∀ y, Upper (P y)) :
    Continuous (weights M P c) := by
  have hh := M.coefficients_cont hw h hc (fun y => (hp y).1)
  exact (hh.comp continuous_fst).star.mul (hh.comp continuous_snd)

variable [CompactSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]

omit [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
  [BorelSpace Y] [IsFiniteMeasure μ] in
lemma stress_wide (P : Y → Config r) (c : Y → ℂ) (s : ℝ) :
    J.stress μ P c s = J.wide (doubles μ) (pairs P s) (weights M P c) := rfl

/-- One compact flux value, with all tensor entries fixed by the fields. -/
def FluxAt (P : Y → Config r) (c : Y → ℂ) (s : ℝ) (κ Q : ℂ) : Prop :=
  ∃ w : Flux.WardCut (locus (pairs P s)), Q = κ * ∑ i, Flux.eval (w.grad i) (J.stress μ P c s 0 i)

def classicalPair (hw : W.Fixed) (h : Moving P) (hc : Continuous c)
    (hp : ∀ y, Upper (P y)) (hs : 0 ≤ s) :
    Flux.ClassicalStress (locus (pairs P s)) :=
  J.classical (doubles μ) hw (h.pairs s) (weights_cont M hw h hc hp)
    (simple_pairs hp hs) _ off_locus

lemma classicalPair_curl (hw : W.Fixed) (h : Moving P) (hc : Continuous c)
    (hp : ∀ y, Upper (P y)) (hs : 0 ≤ s) (i j k : Ix) :
    (J.classicalPair μ hw h hc hp hs).curl i j k = J.K μ P c s i j k :=
  classical_curl _ _ _ _

def classicalWard (hw : W.Fixed) (h : Moving P) (hc : Continuous c)
    (hp : ∀ y, Upper (P y)) (hr : ∀ y, Enclosed R (P y)) (hs : 2 ≤ s)
    {κ Q : ℂ} (hQ : J.FluxAt μ P c s κ Q) :
    Flux.ClassicalWard A.input.R (fun j => J.middle μ P c j s) κ Q where
  S := region hp hr hs
  stress := J.classicalPair μ hw h hc hp (by linarith)
  one := hQ
  read := by
    intro j x
    erw [J.classicalPair_curl]
    rfl
  exterior := by
    intro i k
    erw [J.classicalPair_curl]
    have h0 : 0 ≤ s := by linarith
    exact J.exterior (doubles μ) hw (h.pairs s) (weights_cont M hw h hc hp)
      (simple_pairs hp h0) (enclosed_pairs hr h0) i 0 k

def flux (P : Y → Config r) (c : Y → ℂ) (s : ℝ) (κ : ℂ)
    (w : Flux.WardCut (locus (pairs P s))) :=
  κ * ∑ i, Flux.eval (w.grad i) (J.stress μ P c s 0 i)

theorem continuous_middle (hw : W.Fixed) (h : Moving P) (hc : Continuous c)
    (hp : ∀ y, Upper (P y)) (hr : ∀ y, Enclosed R (P y)) (hs : 2 ≤ s) (j : Fin 3) :
    Continuous (J.middle μ P c j s) := by
  let S := region hp hr hs
  let B := max S.L 0 + 1
  have hB : S.L < B := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have h0 : 0 < B := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  let w := S.cut hB h0
  have hQ : J.FluxAt μ P c s 1 (J.flux μ P c s 1 w) := ⟨w,rfl⟩
  exact (J.classicalWard μ hw h hc hp hr hs hQ).localWard.continuous j

theorem flux_unique (hw : W.Fixed) (h : Moving P) (hc : Continuous c)
    (hp : ∀ y, Upper (P y)) (hs : 0 ≤ s) (κ : ℂ)
    (a b : Flux.WardCut (locus (pairs P s))) :
    J.flux μ P c s κ a = J.flux μ P c s κ b := by
  let S := J.classicalPair μ hw h hc hp hs
  have he := S.weak.flux_independent 0 a b
  simp only [Flux.Stress.flux,Flux.ClassicalStress.apply] at he
  exact congrArg (κ * ·) he

end SpinGap.Pilot.Wightman.Multiplet.Contains
