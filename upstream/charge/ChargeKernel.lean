module

public import ChargeStrip

@[expose] public section

open scoped ContDiff

/-! Weak normalization and both holomorphic branches on a common strip.
The radius is chosen before choosing the spatial cutoff or the field word. -/
open MeasureTheory Set Filter Topology Function
open scoped Real InnerProductSpace
noncomputable section
namespace SpinGap.Pilot.ChargeBoundary
open Profile Tube Wightman
variable {n : ℕ}

def OnStrip (g v : ℂ → ℂ) (Q : ℂ) (R : ℝ) : Prop :=
  0 < R ∧
  (∀ z : ℂ, z.im ≠ 0 → |z.im| ≤ R → HasDerivAt g (v z) z) ∧
  (∀ z : ℂ, z.im ≠ 0 → |z.im| ≤ R → ContinuousAt v z) ∧
  ∀ α : ℝ → ℝ, ContDiff ℝ ∞ α → HasCompactSupport α →
    tsupport α ⊆ Ioo (-R) R → (∫ t, α t) = 1 →
    Tendsto (fun s => ∫ t, α t • Charge.jump g s t) (𝓝[>] 0) (𝓝 Q)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {d : Last.Data E}
    {F : System d L} {a : Fin n → L} {T : L} {i : Fin n} {y : Points n}
    {b : Space3 → ℝ} {hb : ContDiff ℝ ∞ b} {hk : HasCompactSupport b} {R : ℝ}

theorem TimeRule.strip (hw : F.Fixed) (h : TimeRule F T (a i) b hb hk R)
    (hy : y ∈ positive n) {r ρ : ℝ} (hr : GoodWidth i y r)
    (hp : 0 < ρ) (hle : ρ ≤ R) (hlt : ρ < r) :
    OnStrip (charge (F.scalar (prior a i T)) (F.scalar (later a i T)) i y b)
      (velocityCharge (F.scalar (prior a i T)) (F.scalar (later a i T)) i y b)
      (-deriv (fun t : ℝ => value (F.scalar a) (y + t • direction i)) 0) ρ := by
  refine ⟨hp,fun z hz hs => hr.hol _ _ hb.continuous hk hz (hs.trans_lt hlt),?_,?_⟩
  · intro z hz hs
    exact (hr.hol (Joint.partialD (slope i true) (F.scalar (prior a i T)))
      (Joint.partialD (slope i false) (F.scalar (later a i T)))
      hb.continuous hk hz (hs.trans_lt hlt)).continuousAt
  · intro α hα hc hu hv
    exact TimeRule.jump (a := a) (i := i) hw h hy α hα hc
      (hu.trans (Ioo_subset_Ioo (neg_le_neg hle) hle)) hv

end SpinGap.Pilot.ChargeBoundary

namespace SpinGap.Pilot.Wightman.FieldsOn
open Profile Tube ChargeBoundary
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {d : Last.Data E}
    {F : FieldsOn d L} {A : F.CompactStress} {Tag : Type} {r : Tag → ℕ}

/-- The width works for every assignment of labels and every spatial test
for which the local charge condition holds on an interval of radius R. -/
theorem charge_strips (C : F.Components r) (A : F.CompactStress) (i : Fin n)
    {y : Points n} (hy : y ∈ positive n) {R : ℝ} (hR : 0 < R) :
    ∃ ρ ∈ Ioc (0:ℝ) R, ∀ (a : Fin n → L) (b : Space3 → ℝ)
      (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b),
      A.LocalTime (a i) b hb hk R →
      OnStrip (charge (F.system.scalar (prior a i (A.T 0 0)))
                (F.system.scalar (later a i (A.T 0 0))) i y b)
        (velocityCharge (F.system.scalar (prior a i (A.T 0 0)))
          (F.system.scalar (later a i (A.T 0 0))) i y b)
        (-deriv (fun t : ℝ => value (F.system.scalar a) (y + t • direction i)) 0) ρ := by
  obtain ⟨δ,hδ,hd⟩ := width i hy
  have hp : 0 < min R (δ/2) := lt_min hR (half_pos hδ)
  refine ⟨min R (δ/2),⟨hp,min_le_left _ _⟩,?_⟩
  intro a b hb hk h
  exact TimeRule.strip (a := a) (i := i) (C.family.generators C.span).fixed
    h.restrict hy hd hp (min_le_left _ _) ((min_le_right _ _).trans_lt (half_lt_self hδ))

end SpinGap.Pilot.Wightman.FieldsOn
