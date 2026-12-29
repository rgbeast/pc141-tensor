module

public import MultiBumps
public import MultiLine
public import PilotRealTest

/-! Physical Fourier phases and damping in the ordered tube. -/
@[expose] public section

namespace SpinGap.Pilot.Multi

export TensorWightman.QFT.Multi
  (toPoints toEvents to_from realWave wave phase_formula pure physical_phase massClock
   clock_in base base_positive path_phase strict_base damped damped_apply damped_cont
   localTest product_local factor_transform weak)

open Tube
variable {n : ℕ}

lemma toPoints_apply (v : Events n) (i : Fin n) : toPoints n v i = coords.symm (v i) := rfl
lemma toEvents_apply (x : Points n) (i : Fin n) : toEvents n x i = coords (x i) := rfl

end SpinGap.Pilot.Multi
