module

public import WardIndependent
public import WardPhysical

@[expose] public section

open scoped ContDiff

/-! One compact spacetime test per component suffices. Changing the
time smearing uses conservation. Changing the plateau uses locality. -/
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
variable {α β : ℝ → ℝ} {B : L} {φ : SpaceTest} {ρ s : ℝ}

/-- A fixed stress smearing implements the translation law locally. -/
def CompactStress.ImplementsNear (A : F.CompactStress) (B : L) (φ : SpaceTest) : Prop :=
  ∃ U ∈ 𝓝 (0:H4), ∀ ψ : SpaceTest, HasCompactSupport ⇑ψ →
    (∀ z, (ψ z).im = 0) → tsupport ψ ⊆ U → ∀ v : F.domain, implements A B φ ψ v

/-- There is just one time smearing, of unit integral, supported
strictly inside the time window set by one spatial plateau. -/
def CompactStress.OneTest (A : F.CompactStress) (B : L) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∃ b : Space3 → ℝ, ∃ hb : ContDiff ℝ ∞ b, ∃ hk : HasCompactSupport b,
    Plateau b ρ ∧ ∃ α : ℝ → ℝ, ∃ hα : ContDiff ℝ ∞ α, ∃ hc : HasCompactSupport α,
    tsupport α ⊆ Ioo (-ρ) ρ ∧ (∫ t, α t) = 1 ∧ A.ImplementsNear B (stressTest α b hα hc hb hk)

lemma CompactStress.ImplementsNear.adapted (h : A.ImplementsNear B φ) :
    ∃ U ∈ 𝓝 (0:H4), ∀ ψ : SpaceTest, HasCompactSupport ⇑ψ →
      (∀ z, (ψ z).im = 0) → tsupport ψ ⊆ U → ∀ v : F.domain, implements A B φ (adapt ψ) v := by
  obtain ⟨U,hU,he⟩ := h
  obtain ⟨V,hV,hv⟩ := small_adapt zero_lt_one U hU
  exact ⟨V,hV,fun ψ hc hr hu => he (adapt ψ) (adapt_compact hc) (fun z => hr _)
    (fun _ hx => (hv ψ hu hx).1)⟩

lemma CompactStress.LocalTime.original_test (h : A.LocalTime B b hb hk R)
    (hα : ContDiff ℝ ∞ α) (hc : HasCompactSupport α)
    (hu : tsupport α ⊆ Ioo (-R) R) (hm : (∫ t, α t) = 1) :
    A.ImplementsNear B (stressTest α b hα hc hb hk) := by
  obtain ⟨U,hU,he⟩ := h α hα hc hu hm
  let g := Wightman.ordered
  have ht : Tendsto g (𝓝 0) (𝓝 0) := by simpa using! g.continuous.tendsto 0
  refine ⟨g ⁻¹' U,ht hU,?_⟩
  intro ψ hψ hr hv
  have h₀ : HasCompactSupport ⇑(original ψ) := hψ.comp_homeomorph g.symm.toHomeomorph
  have h₁ : MapsTo g.symm (tsupport (original ψ)) (tsupport ψ) :=
    (show MapsTo g.symm (Function.support (original ψ)) (Function.support ψ) from fun _ hx => hx).closure
      g.symm.continuous
  have h₂ : tsupport (original ψ) ⊆ U := by
    intro z hz
    have h' : g (g.symm z) ∈ U := hv (h₁ hz)
    rwa [g.apply_symm_apply] at h'
  have ha := he (original ψ) h₀ (fun _ => hr _) h₂
  rw [adapt_original] at ha
  exact ha

lemma CompactStress.ImplementsNear.retime
    (hα : ContDiff ℝ ∞ α) (hc : HasCompactSupport α)
    (hβ : ContDiff ℝ ∞ β) (hd : HasCompactSupport β)
    (h : A.ImplementsNear B (stressTest β b hβ hd hb hk))
    (hp : Plateau b ρ) (hs : s < ρ)
    (h₁ : tsupport α ⊆ Ioo (-s) s) (h₂ : tsupport β ⊆ Ioo (-s) s)
    (he : (∫ t, α t) = ∫ t, β t) :
    A.ImplementsNear B (stressTest α b hα hc hb hk) := by
  obtain ⟨U,hU,hv⟩ := h
  refine ⟨U ∩ NearZero ((ρ-s)/3),inter_mem hU (near_mem (by linarith)),?_⟩
  intro ψ hψ hr hu v
  exact (A.time_independent B hα hc hβ hd h₁ h₂ he hb hk hp hψ
    (fun _ hx => (hu hx).2)).replace (hv ψ hψ hr (fun _ hx => (hu hx).1) v)

lemma CompactStress.OneTest.charged (h : A.OneTest B) : A.Charged B := by
  obtain ⟨ρ,hρ,b,hb,hk,hp,β,hβ,hd,h₂,hm,hg⟩ := h
  obtain ⟨s,hs,hsρ,hu⟩ := window_bound hd hρ h₂
  refine ⟨b,hb,hk,hp.flat hρ,s,hs,?_⟩
  intro α hα hc h₁ he
  exact (hg.retime hα hc hβ hd hp hsρ h₁ hu (he.trans hm.symm)).adapted

lemma unit_smear (hs : 0 < s) :
    ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧
      tsupport α ⊆ Ioo (-s) s ∧ (∫ t, α t) = 1 := by
  let p : ContDiffBump (0:ℝ) := ⟨s/2/2,s/2,half_pos (half_pos hs),half_lt_self (half_pos hs)⟩
  refine ⟨p.normed volume,p.contDiff_normed,p.hasCompactSupport_normed,?_,p.integral_normed⟩
  intro t ht
  rw [p.tsupport_normed_eq,Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] at ht
  exact abs_lt.mp (ht.trans_lt (half_lt_self hs))

lemma CompactStress.Charged.one_test (h : A.Charged B) : A.OneTest B := by
  obtain ⟨b,hb,hk,ho,R,hR,ht⟩ := h
  obtain ⟨ρ,hρ,hp⟩ := flat_plateau ho
  obtain ⟨α,hα,hc,hu,hm⟩ := unit_smear (lt_min hρ hR)
  have h₁ : tsupport α ⊆ Ioo (-ρ) ρ :=
    hu.trans (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _))
  have h₂ : tsupport α ⊆ Ioo (-R) R :=
    hu.trans (Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _))
  exact ⟨ρ,hρ,b,hb,hk,hp,α,hα,hc,h₁,hm,ht.original_test hα hc h₂ hm⟩

end SpinGap.Pilot.Wightman.FieldsOn
