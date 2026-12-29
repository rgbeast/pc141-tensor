module

public import WardMatrix

@[expose] public section

open scoped ContDiff

/-! A charge condition stated solely in terms of vacuum words.
For any generating set of labels, one stress test per label suffices. -/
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
variable {α : ℝ → ℝ} {B : L} {φ : SpaceTest} {ρ : ℝ}

def LocalVacuumLaw (W : List (L × SpaceTest) → ℂ) (T B : L) (φ : SpaceTest) : Prop :=
  ∃ U ∈ 𝓝 (0:H4), ∀ ψ : SpaceTest, HasCompactSupport ⇑ψ →
    (∀ z, (ψ z).im = 0) → tsupport ψ ⊆ U →
    ∀ l r : List (L × SpaceTest),
      Complex.I * (W (l ++ (T,φ) :: (B,ψ) :: r) - W (l ++ (B,ψ) :: (T,φ) :: r)) =
        W (l ++ (B,-partialLast 0 ψ) :: r)

/-- The real-time assumption on Wightman functions, without operators.
The time and space tests can be chosen separately for each B. -/
def ScalarCharge (W : List (L × SpaceTest) → ℂ) (T B : L) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∃ b : Space3 → ℝ, ∃ hb : ContDiff ℝ ∞ b, ∃ hk : HasCompactSupport b,
    Plateau b ρ ∧ ∃ α : ℝ → ℝ, ∃ hα : ContDiff ℝ ∞ α, ∃ hc : HasCompactSupport α,
    tsupport α ⊆ Ioo (-ρ) ρ ∧ (∫ t, α t) = 1 ∧
      LocalVacuumLaw W T B (stressTest α b hα hc hb hk)

theorem vacuum_law_iff :
    LocalVacuumLaw F.vacuumWord (A.T 0 0) B φ ↔ A.ImplementsNear B φ := by
  constructor
  · rintro ⟨U,hU,h⟩
    exact ⟨U,hU,fun ψ hψ hr hu => implements_of_vacuum (h ψ hψ hr hu)⟩
  · rintro ⟨U,hU,h⟩
    exact ⟨U,hU,fun ψ hψ hr hu => vacuum_iff.mpr (h ψ hψ hr hu)⟩

theorem scalar_one_iff :
    ScalarCharge F.vacuumWord (A.T 0 0) B ↔ A.OneTest B := by
  simp only [ScalarCharge,CompactStress.OneTest,vacuum_law_iff]

theorem scalar_charge_iff :
    ScalarCharge F.vacuumWord (A.T 0 0) B ↔ A.Commutator B :=
  scalar_one_iff.trans (A.one_test_iff B)

/-- Any prescribed strictly interior normalized test works, with a
possibly smaller neighborhood for the other field. -/
theorem prescribed_vacuum_iff
    (hρ : 0 < ρ) (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b) (hp : Plateau b ρ)
    (hα : ContDiff ℝ ∞ α) (hc : HasCompactSupport α)
    (hu : tsupport α ⊆ Ioo (-ρ) ρ) (hm : (∫ t, α t) = 1) :
    LocalVacuumLaw F.vacuumWord (A.T 0 0) B (stressTest α b hα hc hb hk) ↔ A.Commutator B := by
  refine ⟨fun h => scalar_charge_iff.mp ⟨ρ,hρ,b,hb,hk,hp,α,hα,hc,hu,hm,h⟩,?_⟩
  intro h
  obtain ⟨s,hs,hsρ,h₁⟩ := window_bound hc hρ hu
  obtain ⟨R,hR,_,ht⟩ := h.local_time hρ hb hk hp
  obtain ⟨β,hβ,hd,h₂,he⟩ := unit_smear (lt_min hs hR)
  have h₃ : tsupport β ⊆ Ioo (-s) s :=
    h₂.trans (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _))
  have h₄ : tsupport β ⊆ Ioo (-R) R :=
    h₂.trans (Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _))
  exact vacuum_law_iff.mpr
    ((ht.original_test hβ hd h₄ he).retime hα hc hβ hd hp hsρ h₁ h₃ (hm.trans he.symm))

theorem scalar_generators {G : Set L} (hg : Submodule.span ℂ G = ⊤)
    (h : ∀ B ∈ G, ScalarCharge F.vacuumWord (A.T 0 0) B) (D : L) :
    A.Commutator D := by
  have ht : Submodule.span ℂ G ≤ A.chargedSpace := by
    apply Submodule.span_le.mpr
    exact fun _ hB => (scalar_one_iff.mp (h _ hB)).charged
  rw [hg] at ht
  have hd : A.Charged D := ht (Submodule.mem_top : D ∈ (⊤ : Submodule ℂ L))
  exact hd.commutator

end SpinGap.Pilot.Wightman.FieldsOn
