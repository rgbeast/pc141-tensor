module

public import WardIntegral

@[expose] public section

open scoped ContDiff

/-! Translation of an arbitrary finite family of ordered events
from local commutators at those events. -/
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

/-- The minimal one-component real time input used in the proof.
The radius and the spatial plateau may depend on the field. -/
def CompactStress.Charged (A : F.CompactStress) (B : L) : Prop :=
  ∃ b : Space3 → ℝ, ∃ hb : ContDiff ℝ ∞ b, ∃ hk : HasCompactSupport b,
    (b =ᶠ[𝓝 0] fun _ => 1) ∧ ∃ R : ℝ, 0 < R ∧ A.LocalTime B b hb hk R

/-- There is a local cutoff for which the unsigned Euclidean stress
flux is exactly the derivative in a single event time. -/
theorem event_flux (C : F.Components r) (J : M.Contains A.tensor)
    (hq : Multi.ordered q) (h : A.Charged (M.label (u i))) :
    ∃ χ : Four → ℝ, FlatCut (pack u q) χ ∧
      (∀ j, χ (q j) = if i = j then 1 else 0) ∧
      pointFlux J (pack u q) χ = fderiv ℝ (M.schwinger u) q (eventTime i) := by
  obtain ⟨b,hb,hk,ho,R,hR,hr⟩ := h
  have hw := (C.family.generators C.span).fixed
  have ha : 0 < unitTime.1 := zero_lt_one
  obtain ⟨ρ,hρ,he⟩ := (charge_ordered C J hR hr ho ha hq).2
  obtain ⟨θ,hθ,hc,ht,hs,hf⟩ := fit_exists i ha hq hρ.1
  have hg := hf.cut u hθ hc ht hb hk ho
  refine ⟨cylinder (q i) θ b,hg,fun j => (hf.local_values ht ho j).eq_of_nhds,?_⟩
  have hu := he θ hθ ht hs
  rw [vertical_integral J hw u hq hf hθ hb hs hg,neg_inj] at hu
  have hd := (M.schwinger_analytic hw u q (injective_of_order hq)).differentiableAt
  exact hu.trans (hd.lineDeriv_eq_fderiv (v := eventTime i))

/-- Compact Ward identity at strictly ordered points. The cutoff can
have unrelated constant values on the different neighborhoods. -/
theorem ordered_ward (C : F.Components r) (J : M.Contains A.tensor)
    (hq : Multi.ordered q) (h : ∀ i, A.Charged (M.label (u i)))
    {χ : Four → ℝ} (hc : FlatCut (pack u q) χ) :
    pointFlux J (pack u q) χ = fderiv ℝ (M.schwinger u) q
      (fun i => χ (q i) • unitTime) := by
  have hw := (C.family.generators C.span).fixed
  choose f hf hv he using fun i => event_flux C J hq (h i)
  rw [assemble_flux J hw (injective_of_order hq) hc hf hv]
  have hs : (fun i => χ (q i) • unitTime) = ∑ i, χ (q i) • eventTime i := by
    funext j
    simp [Finset.sum_apply,eventTime,spike,smul_ite]
  rw [hs,map_sum]
  simp only [he,_root_.map_smul]

theorem ordered_translation (C : F.Components r) (J : M.Contains A.tensor)
    (hq : Multi.ordered q) (h : ∀ i, A.Charged (M.label (u i)))
    {χ : Four → ℝ} (hc : FlatCut (pack u q) χ) :
    HasDerivAt (fun t : ℝ => M.schwinger u (q + t • (fun i => χ (q i) • unitTime)))
      (pointFlux J (pack u q) χ) 0 := by
  have hw := (C.family.generators C.span).fixed
  rw [ordered_ward C J hq h hc]
  exact (M.schwinger_analytic hw u q (injective_of_order hq)).differentiableAt.hasFDerivAt.hasLineDerivAt _

end SpinGap.Pilot.Wightman.FieldsOn
