module

public import ReehRegion
public import WardVacuum

@[expose] public section

open scoped ContDiff

/-! A family of fixed compact charge tests with room to translate.
The constants are convenient strict interior margins, not physical scales. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace SpinGap.Pilot.Reeh
open Profile Last Last.Bochner
open Reconstruction Cluster Wightman ChargeBoundary
open Corr (SpaceTest)
variable {a : ℝ} {x : H4} {g : SpaceTest}
structure Window where
  α : ℝ → ℝ
  smooth : ContDiff ℝ ∞ α
  compact : HasCompactSupport α
  unit : (∫ t, α t) = 1
  b : Space3 → ℝ
  regular : ContDiff ℝ ∞ b
  bounded : HasCompactSupport b

namespace Window
variable (q : Window)

def test : SpaceTest := stressTest q.α q.b q.smooth q.compact q.regular q.bounded

lemma test_support : HasCompactSupport ⇑q.test :=
  stress_test_compact q.smooth q.compact q.regular q.bounded

def Fits (a : ℝ) (q : Window) :=
  tsupport q.α ⊆ Ioo (-a) a ∧ Plateau q.b (9*a)

def Allows (a : ℝ) (q : Window) :=
  tsupport q.α ⊆ Ioo (-(2*a)) (2*a) ∧ Plateau q.b (8*a)

theorem exists_window (ha : 0 < a) : ∃ q : Window, Fits a q := by
  obtain ⟨α,hα,hc,ht,hu⟩ := FieldsOn.unit_smear ha
  obtain ⟨b,hb,hk,hp⟩ := exists_plateau (show 0 < 9*a by positivity)
  exact ⟨⟨α,hα,hc,hu,b,hb,hk⟩,ht,hp⟩

def moved (x : H4) : Window where
  α t := q.α (t-x 3)
  smooth := q.smooth.comp (contDiff_id.sub contDiff_const)
  compact := q.compact.comp_homeomorph (Homeomorph.subRight _)
  unit := (integral_sub_right_eq_self _ _).trans q.unit
  b y := q.b (y-(x 0,x 1,x 2))
  regular := q.regular.comp (contDiff_id.sub contDiff_const)
  bounded := q.bounded.comp_homeomorph (Homeomorph.subRight _)

lemma moved_test (x : H4) : (q.moved x).test = shiftTest x q.test := by
  apply SchwartzMap.ext
  intro y
  rw [shift_value,test,test,stress_test_value,stress_test_value]
  rfl

variable {q}

lemma Fits.allows (h : Fits a q) (ha : 0 < a) : Allows a q := by
  refine ⟨h.1.trans (Ioo_subset_Ioo (by linarith) (by linarith)),?_⟩
  intro y hy
  exact h.2 y (by linarith)

lemma Fits.moved (h : Fits a q) (hx : x ∈ NearZero a) : Allows a (q.moved x) := by
  constructor
  · intro t ht
    have h₁ : MapsTo (fun u : ℝ => u-x 3) (support (q.moved x).α) (support q.α) :=
      fun _ hv => hv
    have h₂ : t - x 3 ∈ tsupport q.α :=
      h₁.closure (continuous_id.sub continuous_const) ht
    have hs := abs_lt.mpr (h.1 h₂)
    apply abs_lt.mp
    have he := abs_add_le (t - x 3) (x 3)
    rw [sub_add_cancel] at he
    linarith [hx.1]
  · intro y hy
    apply h.2
    have he : Pairing.vec (y-(x 0,x 1,x 2)) = Pairing.vec y - Last.spatial x := by
      ext j
      fin_cases j <;> rfl
    rw [he]
    exact (norm_sub_le _ _).trans (by linarith [hx.2])

end Window

lemma shifted_near (hg : Inside (NearZero a) g) (hx : x ∈ NearZero a) :
    tsupport (shiftTest x g) ⊆ NearZero ((8*a-2*a)/3) := by
  intro y hy
  have hv := hg.2 (shift_support _ _ hy)
  have ht : |y 3 - x 3| < a := hv.1
  have hs : ‖spaceMap y - spaceMap x‖ < a := by
    rw [← map_sub]
    exact hv.2
  have h₁ := abs_add_le (y 3 - x 3) (x 3)
  rw [sub_add_cancel] at h₁
  have h₂ := norm_sub_norm_le (spaceMap y) (spaceMap x)
  have h₃ : ‖spaceMap x‖ < a := hx.2
  exact ⟨by linarith [hx.1],show ‖spaceMap y‖ < _ by linarith⟩

end SpinGap.Pilot.Reeh
