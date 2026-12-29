module

public import WardLabels
public import WardGeometry

@[expose] public section

open scoped ContDiff

/-! Proposition 1b in original coordinates and its two main consequences.
The stress test is real and the ball uses the physical spatial norm. -/
open MeasureTheory Set Filter Topology Function
open scoped Real InnerProductSpace
noncomputable section
namespace SpinGap.Pilot.Wightman.FieldsOn
open Profile Tube ChargeBoundary Multi
open Fields (Args)
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {d : Last.Data E}
    {F : FieldsOn d L} {A : F.CompactStress} {Tag Other : Type} {r : Tag → ℕ} {rank : Other → ℕ}
    {M : Multiplet F.system rank} {i : Fin n} {u : Fin n → Args rank} {q : Points n}
    {a : Four} {b : Space3 → ℝ} {hb : ContDiff ℝ ∞ b} {hk : HasCompactSupport b} {R : ℝ}
open Corr (SpaceTest)
open Fields (Index)
open Diagonal

/-- The local commutator of (5a), on the original common domain.
The permitted time interval may depend on the component and plateau.
The neighborhood of the field may also depend on the normalized test. -/
def CompactStress.Commutator (A : F.CompactStress) (B : L) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ b : Space3 → ℝ, ∀ hb : ContDiff ℝ ∞ b, ∀ hk : HasCompactSupport b,
    Plateau b r → ∃ δ : ℝ, 0 < δ ∧
      ∀ α : ℝ → ℝ, ∀ hα : ContDiff ℝ ∞ α, ∀ hc : HasCompactSupport α,
        tsupport α ⊆ Ioo (-δ) δ → (∫ t, α t) = 1 →
        ∃ U ∈ 𝓝 (0 : H4), ∀ f : SpaceTest, HasCompactSupport ⇑f →
          (∀ z, (f z).im = 0) → tsupport f ⊆ U → Exterior r α f → ∀ v : F.domain,
          Complex.I •
            (F.field (A.T 0 0) (stressTest α b hα hc hb hk) (F.field B f v) -
              F.field B f (F.field (A.T 0 0) (stressTest α b hα hc hb hk) v)) =
            F.field B (-(partialLast 0 f)) v

/-- Every prescribed spatial plateau supplies an admissible strip. -/
theorem CompactStress.Commutator.local_time {B : L} (h : A.Commutator B)
    {r : ℝ} (hr : 0 < r) (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b) (hp : Plateau b r) :
    ∃ R : ℝ, 0 < R ∧ R ≤ r/3 ∧ A.LocalTime B b hb hk R := by
  obtain ⟨δ,hδ,hd⟩ := h r hr b hb hk hp
  have h₀ : 0 < r/3 := by positivity
  refine ⟨min δ (r/3),lt_min hδ h₀,min_le_right _ _,?_⟩
  intro α hα hc hu he
  have h₁ : tsupport α ⊆ Ioo (-δ) δ :=
    hu.trans (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _))
  have h₂ : tsupport α ⊆ Ioo (-(r/3)) (r/3) :=
    hu.trans (Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _))
  obtain ⟨U,hU,hw⟩ := hd α hα hc h₁ he
  obtain ⟨V,hV,hv⟩ := small_adapt h₀ U hU
  refine ⟨V,hV,?_⟩
  intro ψ hψ hψr hψv
  have hs := hv ψ hψv
  exact hw (adapt ψ) (adapt_compact hψ) (fun z => hψr (Wightman.ordered z))
    (fun _ hx => (hs hx).1) (exterior_small h₂ (fun _ hx => (hs hx).2))

lemma CompactStress.Commutator.charged {B : L} (h : A.Commutator B) : A.Charged B := by
  obtain ⟨b,hb,hk,hp⟩ := exists_plateau zero_lt_one
  obtain ⟨R,hR,_,he⟩ := h.local_time zero_lt_one hb hk hp
  exact ⟨b,hb,hk,hp.flat zero_lt_one,R,hR,he⟩

variable {C : F.Components r} {D : ℝ} {H : E →ₗ.[ℂ] E}

/-- (5a) implies the exact signed compact equation (1). -/
theorem proposition_one_b (h : ∀ i, A.Commutator (C.C i)) :
    C.family.EquationOne A.tensor (-1) :=
  equation_from_charges C fun i => (h i).charged

/-- Stage I with only real-time normalization of the current.
The input interval is open. The output includes every nonzero null
momentum, even for unbounded spatial momentum. -/
theorem theorem_one_charge (h : ∀ i, A.Commutator (C.C i))
    (hD : 0 < D) (hσ : A.tensor.spin.map KL.mass (Ioo 0 D) = 0) :
    d.J.projection {p | p ≠ 0 ∧ Last.square p < (D/2)^2} = 0 ∧
    d.J.projection {p | p 3 ∈ Ioo 0 (D/2)} = 0 ∧
    (∃! H : E →ₗ.[ℂ] E, Generates d H ∧ IsSelfAdjoint H ∧
      (∀ z ∈ reducedSpectrum H d.o, z.im = 0 ∧ D/2 ≤ z.re)) ∧
    (∀ u : E, ⟪d.o.Ω,u⟫_ℂ = 0 → ∀ t : ℝ, 0 ≤ t →
      ‖System.heatOp d t u‖ ≤ Real.exp (-(D/2*t)) * ‖u‖) :=
  theorem_one (neg_ne_zero.mpr one_ne_zero) (proposition_one_b h) hD hσ

/-- Two-sided edge comparison with no positive threshold assumed. -/
theorem inequality_two_charge (h : ∀ i, A.Commutator (C.C i))
    (hh : Generates d H) {u : E} (hu : ⟪d.o.Ω,u⟫_ℂ = 0) (hn : u ≠ 0) :
    ∃ m Δ : ℝ, IsLeast (Complex.re '' reducedSpectrum H d.o) m ∧
      IsLeast (massSupport (A.tensor.spin.map KL.mass)) Δ ∧ m ≤ Δ ∧ Δ ≤ 2*m ∧
      (0 < m ↔ 0 < Δ) :=
  inequality_two (neg_ne_zero.mpr one_ne_zero) (proposition_one_b h) hh hu hn

end SpinGap.Pilot.Wightman.FieldsOn
