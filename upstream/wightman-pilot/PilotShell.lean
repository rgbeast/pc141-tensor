module

public import PilotLaplacian

/-! Test-function cutoffs and estimates on dyadic shells. -/
@[expose] public section

namespace SpinGap.Pilot.Tests

export TensorWightman.QFT.Tests
  (cutoff χ diffCut χ_one χ_zero dc_apply dc_zero taper smooth_taper compact_taper annulus
   annulus_one trunc factor expand_shell trunc_fixed factor_bound)

open Modulation

lemma trunc_zero (f : Test) : trunc f 0 = product f χ := by
  apply SchwartzMap.ext
  intro p
  change f p * χ (((2:ℝ)^0)⁻¹ • p) = _
  rw [pow_zero,inv_one,one_smul]
  rfl

end SpinGap.Pilot.Tests
