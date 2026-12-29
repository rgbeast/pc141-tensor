module

public import PilotBoundary

/-! Continuity and Fourier expansion of modulated tests. -/
@[expose] public section

namespace SpinGap.Pilot.Modulation

export TensorWightman.QFT.Modulation
  (budget budget_nonneg product_jet Pure norm_exp exp_bound shift shift_bound
   difference diff_bound shift_sub shift_continuous summable growth product product_apply
   product_comm Test translate translate_apply hat inversion reconstruct expand)

end SpinGap.Pilot.Modulation
