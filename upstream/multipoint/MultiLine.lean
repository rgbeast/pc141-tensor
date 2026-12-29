module

public import MultiSteps
public import PilotRotation
public import PilotBoundary

/-! Complex lines through ordered configurations and transfer between rays. -/
@[expose] public section

namespace SpinGap.Pilot.Multi

export TensorWightman.QFT.Multi
  (path ray strict path_real ray_real ray_one path_zero strict_zero strict_one path_cont
   strict_near ray_cont strict_convex direction_accumulation compare_rays strict_vanishing
   transfer_real transfer_imag)

open Tube
variable {n : ℕ}

lemma ray_regular {x : Points n} (W : Dist n) (v : Points n) (hx : x ∈ positive n) :
    AnalyticAt ℂ (ray W x v) 0 :=
  Residual.line_analytic W 0 (strict_zero v hx)

end SpinGap.Pilot.Multi
