module

public import WardContinuous

@[expose] public section

open scoped ContDiff

/-! Passage to equal times at distinct spatial points. Both sides
are continuous at every separated configuration. -/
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

theorem distinct_times_ward (C : F.Components r) (J : M.Contains A.tensor)
    (ht : Injective (fun j => (q j).1)) (h : ∀ i, A.Charged (M.label (u i)))
    {χ : Four → ℝ} (hc : FlatCut (pack u q) χ) :
    pointFlux J (pack u q) χ = fderiv ℝ (M.schwinger u) q (tangent q χ) := by
  have hw := (C.family.generators C.span).fixed
  have hi : Injective q := fun _ _ he => ht (congrArg Prod.fst he)
  obtain ⟨p,hp⟩ := sort_values ht
  have hc' := hc
  rw [← pack_perm u q p] at hc'
  have hd := ordered_translation (u := u ∘ p) (q := q ∘ p) C J hp (fun j => h (p j)) hc'
  have he : (fun t : ℝ => M.schwinger (u ∘ p)
      ((q ∘ p) + t • (fun j => χ ((q ∘ p) j) • unitTime))) =
      (fun t : ℝ => M.schwinger u (q + t • tangent q χ)) := by
    funext t
    exact M.schwinger_perm hw u p (q + t • tangent q χ)
  rw [he,pack_perm] at hd
  exact hd.unique ((M.schwinger_analytic hw u q hi).differentiableAt.hasFDerivAt.hasLineDerivAt _)

/-- No time-ordering assumption, no requirement that the cutoff be
positive, and no equal-time product at a collision. -/
theorem separated_ward (C : F.Components r) (J : M.Contains A.tensor)
    (hi : Injective q) (h : ∀ i, A.Charged (M.label (u i)))
    {χ : Four → ℝ} (hc : FlatCut (pack u q) χ) :
    pointFlux J (pack u q) χ = fderiv ℝ (M.schwinger u) q (tangent q χ) := by
  have hw := (C.family.generators C.span).fixed
  have hl := (flux_continuous J hw hi hc).tendsto.comp (stagger_tendsto q)
  have hd := ((M.schwinger_analytic hw u).fderiv q hi).continuousAt
  let V := ContinuousLinearMap.apply ℝ ℂ (tangent q χ)
  have hr := (V.continuous.continuousAt.comp hd).tendsto.comp (stagger_tendsto q)
  apply tendsto_nhds_unique (hl.congr' _) hr
  filter_upwards [perturb_times q,(stagger_tendsto q).eventually hc.stable,
    (stagger_tendsto q).eventually (tangent_fixed hc)] with t ht hc' he
  exact (distinct_times_ward C J ht h hc').trans (congrArg _ he)

def displace {Tag : Type} {r : Tag → ℕ} (χ : Four → ℝ) (t : ℝ) (P : Config r) :=
  Multi.change id (fun x => x + t • (χ x • unitTime)) P

theorem configuration_ward (C : F.Components r) (J : M.Contains A.tensor)
    {P : Config rank} (hp : Simple P) (h : ∀ e ∈ P, A.Charged (M.label e.1))
    {χ : Four → ℝ} (hc : FlatCut P χ) :
    HasDerivAt (fun t : ℝ => M.evaluate (displace χ t P)) (pointFlux J P χ) 0 := by
  have hw := (C.family.generators C.span).fixed
  obtain ⟨n,u,q,rfl⟩ := represent P
  have hi := simple_pack.mp hp
  have hg : ∀ i, A.Charged (M.label (u i)) := fun i => h (u i,q i) (mem_pack.mpr ⟨i,rfl⟩)
  have he (t : ℝ) : M.evaluate (displace χ t (pack u q)) =
      M.schwinger u (q + t • tangent q χ) := by
    rw [displace,change_pack,M.evaluate_pack hw]
    rfl
  simp only [he,separated_ward (q := q) (u := u) C J hi hg hc]
  exact (M.schwinger_analytic hw u q hi).differentiableAt.hasFDerivAt.hasLineDerivAt _

end SpinGap.Pilot.Wightman.FieldsOn
