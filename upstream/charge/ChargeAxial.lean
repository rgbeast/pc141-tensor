module

public import ChargeVertical

@[expose] public section

open scoped ContDiff

/-! The one-variable identity including its sign and the choice of a time cutoff. -/
open MeasureTheory Set Filter Topology Function
open scoped Real
noncomputable section
namespace SpinGap.Pilot.ChargeBoundary
variable {g v : ℂ → ℂ} {Q c : ℂ} {R : ℝ} {θ : ℝ → ℝ}

def OnStrip.slice (h : OnStrip g v Q R) (hl : lateral v c)
    (hs : ContDiff ℝ ∞ θ) (ho : θ =ᶠ[𝓝 0] fun _ => 1) (ht : tsupport θ ⊆ Ioo (-R) R) :
    Charge.Slice Q (∫ t in (-R)..R, verticalFlux g (extend v c) θ t) where
  R := R
  pos := h.1
  g := g
  d := extend v c
  hol z hz hr := by rw [extend,ite_eq_right hz]; exact h.2.1 _ hz hr
  lateral := hl.continuous
  weak := h.2.2.2
  χ := θ
  smooth := hs.differentiable (by simp)
  one := ho
  left := image_eq_zero_of_notMem_tsupport (fun h' => lt_irrefl _ (ht h').1)
  right := image_eq_zero_of_notMem_tsupport (fun h' => lt_irrefl _ (ht h').2)
  flux := verticalFlux g (extend v c) θ
  continuous := h.vertical_cont hl hs ho ht
  sides _ _ _ := rfl
  integral := rfl

theorem OnStrip.integral (h : OnStrip g v Q R) (hl : lateral v c)
    (hs : ContDiff ℝ ∞ θ) (ho : θ =ᶠ[𝓝 0] fun _ => 1) (ht : tsupport θ ⊆ Ioo (-R) R) :
    (∫ t in (-R)..R, verticalFlux g (extend v c) θ t) = Q :=
  (h.slice hl hs ho ht).identity

theorem OnStrip.axial (h : OnStrip g v Q R) (hl : lateral v c) :
    Tendsto (fun s => Charge.jump g s 0) (𝓝[>] 0) (𝓝 Q) := by
  let θ : ContDiffBump (0:ℝ) := ⟨R/2/2,R/2,half_pos (half_pos h.1),half_lt_self (half_pos h.1)⟩
  have ht : tsupport θ ⊆ Ioo (-R) R := by
    intro t he
    rw [θ.tsupport_eq,Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] at he
    exact abs_lt.mp (he.trans_lt (half_lt_self h.1))
  let W := h.slice hl θ.contDiff θ.eventuallyEq_one ht
  exact W.identity ▸ W.axial_limit

end SpinGap.Pilot.ChargeBoundary
