module

public import WardExterior
public import WardPrimitive

@[expose] public section

open scoped ContDiff

/-! Conservation and locality compare genuine smeared operators on
the original domain. No limiting operator-valued charge is used. -/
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
variable {α β γ : ℝ → ℝ} {ψ : SpaceTest} {ρ a : ℝ} {c : Space3 → ℝ}

lemma CompactStress.time_to_rim (A : F.CompactStress)
    (hα : ContDiff ℝ ∞ α) (hαk : HasCompactSupport α)
    (hβ : ContDiff ℝ ∞ β) (hβk : HasCompactSupport β)
    (hγ : ContDiff ℝ ∞ γ) (hγk : HasCompactSupport γ)
    (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b)
    (hd : deriv γ = fun t => α t - β t) (v : F.domain) :
    F.field (A.T 0 0) (stressTest α b hα hαk hb hk - stressTest β b hβ hβk hb hk) v =
      ∑ k : Fin 3, F.field (A.T k.succ 0)
        (stressTest γ (gradient b k) hγ hγk (gradient_smooth hb k) (gradient_compact hk k)) v := by
  have he := A.divergence 0 _ (stress_test_compact hγ hγk hb hk) v
  rw [Fin.sum_univ_succ] at he
  simp only [test_time_difference hα hαk hβ hβk hγ hγk hb hk hd,test_space,Polarization.sign,
    ↓reduceIte,Fin.succ_ne_zero,Complex.ofReal_one,Complex.ofReal_neg,one_smul,neg_smul,
    Finset.sum_neg_distrib,← sub_eq_add_neg,sub_eq_zero] at he
  exact he

def commutes (A : F.CompactStress) (B : L) (φ ψ : SpaceTest) :=
  ∀ v : F.domain, F.field (A.T 0 0) φ (F.field B ψ v) = F.field B ψ (F.field (A.T 0 0) φ v)

theorem CompactStress.time_independent (A : F.CompactStress) (B : L)
    (hα : ContDiff ℝ ∞ α) (hαk : HasCompactSupport α)
    (hβ : ContDiff ℝ ∞ β) (hβk : HasCompactSupport β)
    (ha : tsupport α ⊆ Ioo (-a) a) (hu : tsupport β ⊆ Ioo (-a) a)
    (he : (∫ t, α t) = ∫ t, β t)
    (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b) (hp : Plateau b ρ)
    (hψ : HasCompactSupport ⇑ψ) (hv : tsupport ψ ⊆ NearZero ((ρ-a)/3)) :
    commutes A B (stressTest α b hα hαk hb hk - stressTest β b hβ hβk hb hk) ψ := by
  obtain ⟨γ,hγ,hγk,hs,hd⟩ := primitive_difference hα hαk hβ hβk ha hu he
  have ht := A.time_to_rim hα hαk hβ hβk hγ hγk hb hk hd
  intro v
  rw [ht,ht,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply F.locality _ _ _ _ (stress_test_compact _ _ _ _) hψ
  exact exterior_test _ _ _ _ hs (fun _ h => hp.gradient k h) hv

theorem CompactStress.space_independent (A : F.CompactStress) (B : L)
    (hα : ContDiff ℝ ∞ α) (hαk : HasCompactSupport α) (ha : tsupport α ⊆ Ioo (-a) a)
    (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b) (hp : Plateau b ρ)
    (hc : ContDiff ℝ ∞ c) (hl : HasCompactSupport c) (hq : Plateau c ρ)
    (hψ : HasCompactSupport ⇑ψ) (hv : tsupport ψ ⊆ NearZero ((ρ-a)/3)) :
    commutes A B (stressTest α b hα hαk hb hk - stressTest α c hα hαk hc hl) ψ := by
  rw [test_spatial_difference]
  apply F.locality _ _ _ _ (stress_test_compact _ _ _ _) hψ
  exact exterior_test _ _ _ _ (ha.trans Ioo_subset_Icc_self)
    (fun _ h => plateau_difference hp hq h) hv

def implements (A : F.CompactStress) (B : L) (φ ψ : SpaceTest) (v : F.domain) :=
  Complex.I •
    (F.field (A.T 0 0) φ (F.field B ψ v) - F.field B ψ (F.field (A.T 0 0) φ v)) =
    F.field B (-(partialLast 0 ψ)) v

lemma commutes.replace {B : L} {φ τ : SpaceTest} (h : commutes A B (φ - τ) ψ)
    {v : F.domain} (he : implements A B τ ψ v) : implements A B φ ψ v := by
  have ht := h v
  simp only [map_sub,LinearMap.sub_apply] at ht
  rw [implements,sub_eq_sub_iff_add_eq_add.mpr ((sub_eq_sub_iff_add_eq_add.mp ht).trans (add_comm _ _))]
  exact he

end SpinGap.Pilot.Wightman.FieldsOn
