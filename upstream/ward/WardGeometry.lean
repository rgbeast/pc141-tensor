module

public import ChargeOriginal

@[expose] public section

open scoped ContDiff

/-! A spatial plateau and spacelike separation in the original
time-last coordinates. The norm of the spatial vector is Euclidean. -/
open MeasureTheory Set Filter Topology Function
open scoped Real InnerProductSpace
noncomputable section
namespace SpinGap.Pilot.ChargeBoundary
open Profile Tube
variable {n : ℕ}
open Wightman
open Corr (SpaceTest)
open Metric

def Plateau (b : Space3 → ℝ) (r : ℝ) :=
  ∀ y, ‖Pairing.vec y‖ ≤ r → b y = 1

def Exterior (r : ℝ) (α : ℝ → ℝ) (f : SpaceTest) :=
  ∀ t ∈ tsupport α, ∀ y : Space3, r ≤ ‖Pairing.vec y‖ →
    ∀ z ∈ tsupport f, Last.square (Last.pos (t,y)-z) < 0

def NearZero (r : ℝ) := {p : H4 | |p 3| < r ∧ ‖Last.spatial p‖ < r}

variable {r : ℝ} {b : Space3 → ℝ} {α : ℝ → ℝ}

lemma near_mem (hr : 0 < r) : NearZero r ∈ 𝓝 (0:H4) := by
  have h : Continuous (fun z : H4 => z 3) := by fun_prop
  have k : Continuous Last.spatial :=
    Pairing.basisChange.symm.continuous.comp (continuous_snd.comp Last.pos.symm.continuous)
  have h₀ : Last.spatial 0 = 0 := by ext j; fin_cases j <;> rfl
  exact inter_mem (h.abs.continuousAt.eventually (gt_mem_nhds (by simpa using! hr : |(0:H4) 3| < r)))
    (k.norm.continuousAt.eventually (gt_mem_nhds (by simpa [h₀] using! hr : ‖Last.spatial 0‖ < r)))

lemma Plateau.flat (hr : 0 < r) (h : Plateau b r) : b =ᶠ[𝓝 0] fun _ => 1 := by
  have ht := Pairing.basisChange.symm.continuous.norm.continuousAt.eventually
    (gt_mem_nhds (by simpa using! hr : ‖Pairing.basisChange.symm 0‖ < r))
  exact ht.mono (fun y hy => h y (le_of_lt hy))

lemma exists_plateau (hr : 0 < r) :
    ∃ b : Space3 → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ Plateau b r := by
  let g : ContDiffBump (0 : Pairing.V) := ⟨r,r+1,hr,lt_add_one _⟩
  refine ⟨g ∘ Pairing.basisChange.symm,g.contDiff.comp Pairing.basisChange.symm.contDiff,
    g.hasCompactSupport.comp_homeomorph Pairing.basisChange.symm.toHomeomorph,?_⟩
  intro y hy
  apply g.one_of_mem_closedBall
  rw [mem_closedBall,dist_zero_right]
  exact hy

lemma flat_plateau (h : b =ᶠ[𝓝 0] fun _ => 1) : ∃ r, 0 < r ∧ Plateau b r := by
  have ht : Tendsto Pairing.basisChange (𝓝 0) (𝓝 0) := by
    simpa using! Pairing.basisChange.continuous.tendsto 0
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp (ht.eventually h)
  refine ⟨r,hr,fun y hy => ?_⟩
  exact hb (a := Pairing.vec y) (by rw [mem_closedBall,dist_zero_right]; exact hy)

lemma outside_square {t : ℝ} {y : Space3} {z : H4} (ht : |t| < r/3)
    (hy : r ≤ ‖Pairing.vec y‖) (hz : z ∈ NearZero (r/3)) :
    Last.square (Last.pos (t,y)-z) < 0 := by
  have he : Last.spatial (Last.pos (t,y)-z) = Pairing.vec y - Last.spatial z := by
    ext j
    fin_cases j <;> rfl
  have h₁ : |t - z 3| < r/3 + r/3 := (abs_sub _ _).trans_lt (add_lt_add ht hz.1)
  have h₂ : r/3 + r/3 < ‖Pairing.vec y - Last.spatial z‖ := by
    linarith [norm_sub_norm_le (Pairing.vec y) (Last.spatial z),hz.2]
  rw [Last.square,he,sub_neg]
  change (t - z 3)^2 < _
  exact sq_lt_sq.mpr ((h₁.trans h₂).trans_le (le_abs_self _))

lemma exterior_small (hα : tsupport α ⊆ Ioo (-(r/3)) (r/3)) {f : SpaceTest}
    (hf : tsupport f ⊆ NearZero (r/3)) : Exterior r α f :=
  fun _ ht _ hy _ hz => outside_square (abs_lt.mpr (hα ht)) hy (hf hz)

/-- The stress smearing in the original space of field tests. -/
def stressTest (α : ℝ → ℝ) (b : Space3 → ℝ) (hα : ContDiff ℝ ∞ α)
    (hαk : HasCompactSupport α) (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b) :=
  adapt (pairTest α b hα hαk hb hk)

lemma stress_test_value (hα : ContDiff ℝ ∞ α) (hαk : HasCompactSupport α)
    (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b) (x : H4) :
    stressTest α b hα hαk hb hk x = (α (x 3) : ℂ) * b (x 0,x 1,x 2) :=
  pair_apply α b hα hαk hb hk (Last.pos.symm x)

lemma adapt_compact {ψ : SpaceTest} (h : HasCompactSupport ⇑ψ) : HasCompactSupport ⇑(adapt ψ) :=
  h.comp_homeomorph Wightman.ordered.toHomeomorph

lemma small_adapt (hr : 0 < r) (U : Set H4) (hu : U ∈ 𝓝 0) :
    ∃ V ∈ 𝓝 (0 : H4), ∀ f : SpaceTest, tsupport f ⊆ V →
      tsupport (adapt f) ⊆ U ∩ NearZero r := by
  let g := Wightman.ordered
  have ht : Tendsto g.symm (𝓝 0) (𝓝 0) := by simpa using! g.symm.continuous.tendsto 0
  refine ⟨g.symm ⁻¹' (U ∩ NearZero r),ht (inter_mem hu (near_mem hr)),?_⟩
  intro f hf x hx
  have he : g.symm (g x) ∈ U ∩ NearZero r := hf (support_adapt f hx)
  rwa [g.symm_apply_apply] at he

end SpinGap.Pilot.ChargeBoundary
