module

public import WardRim

@[expose] public section

open scoped ContDiff

/-! The ordinary jump at one event from the real time charge.
No continuation, rim agreement or Euclidean identity is an input. -/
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

/-- Both sides of the charge have a common *derivative* germ on the
rim. Neither side needs to have a point value at equal time. -/
theorem charge_ordered (C : F.Components r) (J : M.Contains A.tensor)
    (hR : 0 < R) (h : A.LocalTime (M.label (u i)) b hb hk R)
    (ho : b =ᶠ[𝓝 0] fun _ => 1) (ha : 0 < a.1) (hq : Multi.ordered q) :
    let g := fieldCharge A.tensor (M.label ∘ u) i (gaps a q) b
    let Q := -deriv (fun t : ℝ => M.schwinger u (q + t • eventTime i)) 0
    Tendsto (fun s => Charge.jump g s 0) (𝓝[>] 0) (𝓝 Q) ∧
    ∃ ρ ∈ Ioc (0:ℝ) R, ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → (θ =ᶠ[𝓝 0] fun _ => 1) →
      tsupport θ ⊆ Ioo (-ρ) ρ →
      (∫ t in (-ρ)..ρ, verticalFlux g
        (ChargeBoundary.extend (rim A.tensor (M.label ∘ u) i (gaps a q) b)
          (rimAtZero b (fun k => fill (rimValue A.tensor (M.label ∘ u) i (gaps a q) k))))
          θ t) = Q := by
  have hw := (C.family.generators C.span).fixed
  have hy := (gaps_positive ha).mpr hq
  have he := charge_integral (A := A) (a := M.label ∘ u) (i := i)
    C hR h hy (rim_common J hw u i ha hq ho)
  rw [response_axis M hw u i hy] at he
  exact he

end SpinGap.Pilot.Wightman.FieldsOn
