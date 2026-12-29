module

public import ChargeCollar

@[expose] public section

open scoped ContDiff

/-! The one-event conclusion for a genuine stress tensor. Its extra
hypothesis is local and only concerns separated spatial points. -/
open MeasureTheory Set Filter Topology Function
open scoped Real InnerProductSpace
noncomputable section
namespace SpinGap.Pilot.ChargeBoundary
open Profile Tube Wightman
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {d : Last.Data E} {F : System d L}
    {i : Fin n} {y : Points n} {b : Space3 → ℝ} {a : Fin n → L} {A : StressTensor F}

def rimAtZero (b : Space3 → ℝ) (H : Fin 3 → ℂ → Space3 → ℂ) :=
  -∑ k : Fin 3, ∫ x, gradient b k x • H k 0 x

theorem lateral_rim {H : Fin 3 → ℂ → Space3 → ℂ}
    (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b)
    (hh : ∀ k, Common (gradient b k) (rimValue A a i y k) (H k)) :
    lateral (rim A a i y b) (rimAtZero b H) := by
  have ht (k) := (hh k).limit (gradient_cont hb k) (gradient_compact hk k)
  unfold lateral at ht
  exact (tendsto_finsetSum Finset.univ (fun k _ => ht k)).neg

def fieldCharge (A : StressTensor F) (a : Fin n → L) (i : Fin n)
    (y : Points n) (b : Space3 → ℝ) :=
  charge (F.scalar (prior a i (A.T 0 0))) (F.scalar (later a i (A.T 0 0))) i y b

def response (F : System d L) (a : Fin n → L) (i : Fin n) (y : Points n) :=
  -deriv (fun t : ℝ => value (F.scalar a) (y + t • direction i)) 0

theorem TimeRule.rim_strip {hb : ContDiff ℝ ∞ b} {hk : HasCompactSupport b}
    (hw : F.Fixed) {R : ℝ} (h : TimeRule F (A.T 0 0) (a i) b hb hk R)
    (hy : y ∈ positive n) {r ρ : ℝ} (hr : GoodWidth i y r)
    (hp : 0 < ρ) (hle : ρ ≤ R) (hlt : ρ < r) :
    OnStrip (fieldCharge A a i y b) (rim A a i y b) (response F a i y) ρ := by
  have hs := TimeRule.strip (a := a) (i := i) hw h hy hr hp hle hlt
  refine ⟨hp,?_,?_,hs.2.2.2⟩
  · intro z hz ht
    rw [← hr.rim_formula hz (ht.trans_lt hlt) A a hb hk]
    exact hs.2.1 z hz ht
  · intro z hz ht
    apply (hs.2.2.1 z hz ht).congr
    filter_upwards [Complex.continuous_im.continuousAt.eventually (eventually_ne_nhds hz),
      Complex.continuous_im.abs.continuousAt.eventually (gt_mem_nhds (ht.trans_lt hlt))]
      with w hn hu
    exact hr.rim_formula hn hu A a hb hk

end SpinGap.Pilot.ChargeBoundary

namespace SpinGap.Pilot.Wightman.FieldsOn
open Profile Tube ChargeBoundary
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {d : Last.Data E}
    {F : FieldsOn d L} {A : F.CompactStress} {Tag : Type} {r : Tag → ℕ}
    {a : Fin n → L} {i : Fin n} {y : Points n} {b : Space3 → ℝ}
    {hb : ContDiff ℝ ∞ b} {hk : HasCompactSupport b} {R : ℝ}

theorem charge_rim (C : F.Components r) (hR : 0 < R) (h : A.LocalTime (a i) b hb hk R)
    (hy : y ∈ positive n) :
    ∃ ρ ∈ Ioc (0:ℝ) R, OnStrip (fieldCharge A.tensor a i y b)
      (rim A.tensor a i y b) (ChargeBoundary.response F.system a i y) ρ := by
  obtain ⟨δ,hδ,hd⟩ := width i hy
  have hp : 0 < min R (δ/2) := lt_min hR (half_pos hδ)
  exact ⟨min R (δ/2),⟨hp,min_le_left _ _⟩,TimeRule.rim_strip (a := a) (i := i)
    (A := A.tensor) (C.family.generators C.span).fixed h.restrict hy hd hp (min_le_left _ _)
    ((min_le_right _ _).trans_lt (half_lt_self hδ))⟩

/-- A common continuous germ for each spatial component on the support
of the matching cutoff derivative suffices for the point jump and the
vertical integral. The charge itself can be singular at zero. -/
theorem charge_integral (C : F.Components r) (hR : 0 < R) (h : A.LocalTime (a i) b hb hk R)
    (hy : y ∈ positive n) {H : Fin 3 → ℂ → Space3 → ℂ}
    (hh : ∀ k, Common (gradient b k) (rimValue A.tensor a i y k) (H k)) :
    Tendsto (fun s => Charge.jump (fieldCharge A.tensor a i y b) s 0)
      (𝓝[>] 0) (𝓝 (ChargeBoundary.response F.system a i y)) ∧
    ∃ ρ ∈ Ioc (0:ℝ) R, ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → (θ =ᶠ[𝓝 0] fun _ => 1) →
      tsupport θ ⊆ Ioo (-ρ) ρ →
      (∫ t in (-ρ)..ρ, verticalFlux (fieldCharge A.tensor a i y b)
        (extend (rim A.tensor a i y b) (rimAtZero b H)) θ t) = ChargeBoundary.response F.system a i y := by
  obtain ⟨ρ,hρ,hs⟩ := charge_rim (A := A) (a := a) (i := i) C hR h hy
  have hl := lateral_rim hb hk hh
  exact ⟨hs.axial hl,ρ,hρ,fun _ ht ho hu => hs.integral hl ht ho hu⟩

end SpinGap.Pilot.Wightman.FieldsOn
