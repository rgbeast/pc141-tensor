module

public import ChargeTime
public import MultiCompactStress

@[expose] public section

open scoped ContDiff

/-! The input on the common invariant domain of Theorem 1. -/
open MeasureTheory Set Filter Topology Function
open scoped Real InnerProductSpace
noncomputable section
namespace SpinGap.Pilot.Wightman.FieldsOn
open Profile Tube ChargeBoundary SpinGap.Pilot.Wightman.System
open TensorWightman.QFT.Wightman.System (domain field)
open Corr (SpaceTest)
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {d : Last.Data E}
    {F : FieldsOn d L} {A : F.CompactStress} {Tag : Type} {r : Tag → ℕ}

/-- Local time-translation normalization for a fixed spatial cutoff.
The neighborhood of the field may depend on the real time test. -/
def CompactStress.LocalTime (A : F.CompactStress) (B : L) (b : Space3 → ℝ)
    (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b) (R : ℝ) : Prop :=
  ∀ α : ℝ → ℝ, ∀ hα : ContDiff ℝ ∞ α, ∀ hc : HasCompactSupport α,
    tsupport α ⊆ Ioo (-R) R → (∫ t, α t) = 1 →
    ∃ U ∈ 𝓝 (0 : H4), ∀ ψ : SpaceTest, HasCompactSupport ⇑ψ →
      (∀ v, (ψ v).im = 0) → tsupport ψ ⊆ U → ∀ v : F.domain,
      Complex.I •
        (F.field (A.T 0 0) (adapt (pairTest α b hα hc hb hk)) (F.field B (adapt ψ) v) -
          F.field B (adapt ψ) (F.field (A.T 0 0) (adapt (pairTest α b hα hc hb hk)) v)) =
        F.field B (-(partialLast 0 (adapt ψ))) v

variable {b : Space3 → ℝ} {hb : ContDiff ℝ ∞ b} {hk : HasCompactSupport b} {R : ℝ}

theorem CompactStress.LocalTime.restrict {B : L} (h : A.LocalTime B b hb hk R) :
    TimeRule F.system (A.T 0 0) B b hb hk R := by
  intro α hα hc hu hv
  obtain ⟨U,hU,he⟩ := h α hα hc hu hv
  refine ⟨U,hU,?_⟩
  intro ψ h₁ h₂ h₃ v
  apply F.eq_in
  change F.insert (Complex.I •
    (F.restricted (A.T 0 0) (adapt (pairTest α b hα hc hb hk)) (F.restricted B (adapt ψ) v) -
      F.restricted B (adapt ψ) (F.restricted (A.T 0 0) (adapt (pairTest α b hα hc hb hk)) v))) =
    F.insert (F.restricted B (-(partialLast 0 (adapt ψ))) v)
  simp only [_root_.map_smul,map_sub,F.restrict_eq]
  exact he ψ h₁ h₂ h₃ (F.insert v)

/-- From the local commutator on the original domain to the weak jump
for a letter in any ordered word, with no Euclidean flux hypothesis. -/
theorem weak_jump_from_charge (C : F.Components r) {a : Fin n → L} {i : Fin n}
    (h : A.LocalTime (a i) b hb hk R) {y : Points n} (hy : y ∈ positive n) :
    ∀ α : ℝ → ℝ, ContDiff ℝ ∞ α → HasCompactSupport α →
      tsupport α ⊆ Ioo (-R) R → (∫ t, α t) = 1 →
      Tendsto (fun s => ∫ t, α t • Charge.jump
        (charge (F.system.scalar (prior a i (A.T 0 0)))
          (F.system.scalar (later a i (A.T 0 0))) i y b) s t)
        (𝓝[>] 0) (𝓝 (-deriv (fun t : ℝ =>
          value (F.system.scalar a) (y + t • direction i)) 0)) :=
  TimeRule.jump (a := a) (i := i) (C.family.generators C.span).fixed h.restrict hy

end SpinGap.Pilot.Wightman.FieldsOn
