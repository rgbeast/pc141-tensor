module

public import ChargeEndpoint

@[expose] public section

open scoped ContDiff

/-! Public forms of the local operator hypothesis, weak boundary value
and intermediate steps. In the final test the entire input is expanded. -/
set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Function
open scoped Real InnerProductSpace
open SpinGap SpinGap.Profile SpinGap.Tube SpinGap.Pilot
open SpinGap.Pilot.Wightman SpinGap.Pilot.ChargeBoundary
open Corr (SpaceTest)

namespace ChargeContract

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {d : Last.Data E}
    {Tag : Type} {r : Tag → ℕ} {a : Fin n → L} {i : Fin n} {y : Points n}
    {b : Space3 → ℝ} {hb : ContDiff ℝ ∞ b} {hk : HasCompactSupport b} {R : ℝ}
    {W : Wightman.System d L} {T : L} {φ : SpaceTest}

example (D : Dist n) (f : RawTest n) :
    Tendsto (fun k => D (multiply i (center k) f)) atTop (𝓝 (D f)) :=
  multiply_limit i D f

example (D : Dist n) (hy : y ∈ positive n) :
    HasDerivAt (fun t : ℝ => value D (y + t • direction i))
      (D (Joint.mult (wickTime i) (euclideanTest y))) 0 :=
  ChargeBoundary.derivative D i hy

example (h : LocalRule W T (a i) φ) : MatrixRule W T a i φ :=
  h.matrix

example (h : MatrixRule W T a i φ) (hw : W.Fixed) :
    RealLaw (W.scalar (prior a i T)) (W.scalar (later a i T)) (W.scalar a) i φ :=
  h.lift hw

example (h : LocalRule W T (a i) φ) (hw : W.Fixed) (hy : y ∈ positive n) :
    Tendsto (fun s => ∫ v, φ v *
      (reading (W.scalar (prior a i T)) i true (Cone.exponent n y) s v -
       reading (W.scalar (later a i T)) i false (Cone.exponent n y) s v)) (𝓝[>] 0)
      (𝓝 (-deriv (fun t : ℝ => value (W.scalar a) (y + t • direction i)) 0)) :=
  h.weak hw hy

example (h : TimeRule W T (a i) b hb hk R) (hw : W.Fixed) (hy : y ∈ positive n) :
    ∀ α : ℝ → ℝ, ContDiff ℝ ∞ α → HasCompactSupport α →
      tsupport α ⊆ Ioo (-R) R → (∫ t, α t) = 1 →
      Tendsto (fun s => ∫ t, α t • Charge.jump
        (charge (W.scalar (prior a i T)) (W.scalar (later a i T)) i y b) s t)
        (𝓝[>] 0) (𝓝 (-deriv (fun t : ℝ => value (W.scalar a) (y + t • direction i)) 0)) :=
  h.jump hw hy

variable {F : FieldsOn d L} {A : F.CompactStress}

example (h : A.LocalTime (a i) b hb hk R) :
    TimeRule F.system (A.T 0 0) (a i) b hb hk R :=
  h.restrict

example (C : F.Components r) (hy : y ∈ positive n)
    (h :
      ∀ α : ℝ → ℝ, ∀ hα : ContDiff ℝ ∞ α, ∀ hc : HasCompactSupport α,
        tsupport α ⊆ Ioo (-R) R → (∫ t, α t) = 1 →
        ∃ U ∈ 𝓝 (0 : H4), ∀ ψ : SpaceTest, HasCompactSupport ⇑ψ →
          (∀ v, (ψ v).im = 0) → tsupport ψ ⊆ U → ∀ v : F.domain,
          Complex.I •
            (F.field (A.T 0 0) (adapt (pairTest α b hα hc hb hk)) (F.field (a i) (adapt ψ) v) -
              F.field (a i) (adapt ψ) (F.field (A.T 0 0) (adapt (pairTest α b hα hc hb hk)) v)) =
            F.field (a i) (-(partialLast 0 (adapt ψ))) v) :
    ∀ α : ℝ → ℝ, ContDiff ℝ ∞ α → HasCompactSupport α →
      tsupport α ⊆ Ioo (-R) R → (∫ t, α t) = 1 →
      Tendsto (fun s => ∫ t, α t • Charge.jump
        (charge (F.system.scalar (prior a i (A.T 0 0)))
          (F.system.scalar (later a i (A.T 0 0))) i y b) s t)
        (𝓝[>] 0) (𝓝 (-deriv (fun t : ℝ =>
          value (F.system.scalar a) (y + t • direction i)) 0)) :=
  FieldsOn.weak_jump_from_charge (A := A) (a := a) (i := i) (b := b) (hb := hb) (hk := hk) C h hy

example {O : StressTensor W} {z : ℂ} (h : GoodWidth i y R) (hz : z.im ≠ 0) (hr : |z.im| < R)
    (a : Fin n → L) (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b) :
    velocityCharge (W.scalar (prior a i (O.T 0 0))) (W.scalar (later a i (O.T 0 0))) i y b z =
      -∑ k : Fin 3, ∫ x, fderiv ℝ b x (Lie.dir k) • rimValue O a i y k z x :=
  h.rim_formula hz hr O a hb hk

example {g v : ℂ → ℂ} {Q c : ℂ} (h : OnStrip g v Q R)
    (hl : Tendsto v (𝓝[{z : ℂ | z.im ≠ 0}] 0) (𝓝 c)) :
    Tendsto (fun s => Charge.jump g s 0) (𝓝[>] 0) (𝓝 Q) :=
  h.axial hl

example (C : F.Components r) (A : F.CompactStress) (i : Fin n)
    (hy : y ∈ positive n) (hR : 0 < R) :
    ∃ ρ ∈ Ioc (0:ℝ) R, ∀ (a : Fin n → L) (b : Space3 → ℝ)
      (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b),
      A.LocalTime (a i) b hb hk R →
      OnStrip (charge (F.system.scalar (prior a i (A.T 0 0)))
                (F.system.scalar (later a i (A.T 0 0))) i y b)
        (velocityCharge (F.system.scalar (prior a i (A.T 0 0)))
          (F.system.scalar (later a i (A.T 0 0))) i y b)
        (-deriv (fun t : ℝ => value (F.system.scalar a) (y + t • direction i)) 0) ρ :=
  FieldsOn.charge_strips C A i hy hR

example (C : F.Components r) (hR : 0 < R) (h : A.LocalTime (a i) b hb hk R)
    (hy : y ∈ positive n) :
    ∃ ρ ∈ Ioc (0:ℝ) R, OnStrip (fieldCharge A.tensor a i y b)
      (rim A.tensor a i y b) (ChargeBoundary.response F.system a i y) ρ :=
  FieldsOn.charge_rim (A := A) (a := a) (i := i) C hR h hy

example (C : F.Components r) (hR : 0 < R) (h : A.LocalTime (a i) b hb hk R)
    (hy : y ∈ positive n) {H : Fin 3 → ℂ → Space3 → ℂ}
    (hh : ∀ k, Common (gradient b k) (rimValue A.tensor a i y k) (H k)) :
    Tendsto (fun s => Charge.jump (fieldCharge A.tensor a i y b) s 0)
      (𝓝[>] 0) (𝓝 (ChargeBoundary.response F.system a i y)) ∧
    ∃ ρ ∈ Ioc (0:ℝ) R, ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → (θ =ᶠ[𝓝 0] fun _ => 1) →
      tsupport θ ⊆ Ioo (-ρ) ρ →
      (∫ t in (-ρ)..ρ, verticalFlux (fieldCharge A.tensor a i y b)
        (extend (rim A.tensor a i y b) (rimAtZero b H)) θ t) = ChargeBoundary.response F.system a i y :=
  FieldsOn.charge_integral (A := A) (a := a) (i := i) C hR h hy hh

end ChargeContract

#print axioms SpinGap.Pilot.Wightman.FieldsOn.weak_jump_from_charge
#print axioms SpinGap.Pilot.Wightman.FieldsOn.CompactStress.LocalTime.restrict
#print axioms SpinGap.Pilot.ChargeBoundary.TimeRule.jump
#print axioms SpinGap.Pilot.ChargeBoundary.LocalRule.weak
#print axioms SpinGap.Pilot.ChargeBoundary.MatrixRule.lift
#print axioms SpinGap.Pilot.ChargeBoundary.weak_jump
#print axioms SpinGap.Pilot.ChargeBoundary.reading_limit
#print axioms SpinGap.Pilot.ChargeBoundary.split_limit
#print axioms SpinGap.Pilot.ChargeBoundary.varying_limit
#print axioms SpinGap.Pilot.Wightman.FieldsOn.charge_strips
#print axioms SpinGap.Pilot.Wightman.FieldsOn.charge_rim
#print axioms SpinGap.Pilot.Wightman.FieldsOn.charge_integral
#print axioms SpinGap.Pilot.ChargeBoundary.GoodWidth.rim_formula
#print axioms SpinGap.Pilot.ChargeBoundary.OnStrip.axial
#print axioms SpinGap.Pilot.ChargeBoundary.Common.limit
