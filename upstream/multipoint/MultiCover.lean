module

public import MultiTilt
public import Mathlib.Data.Finset.Sort
public import TensorWightman.Boundary

@[expose] public section

/-! Arbitrarily small tilts separate a finite configuration and avoid two prescribed axes. -/

namespace SpinGap.Pilot.Multi
export TensorWightman.QFT.Multi
  (vector length length_pos axis avoid_vector avoid_axis transverse free_eventually sort_values
   projection projection_zero lim_proj tilted avoid_ties preserve auxiliary third time_auxiliary)
end SpinGap.Pilot.Multi
