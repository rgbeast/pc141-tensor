module

public import PilotRapidity

/-! Shared polarization vectors, complex boosts, Wick rotation and reflections. -/
@[expose] public section

namespace SpinGap.Pilot.Pol

export TensorWightman.QFT.Pol
  (Vec E0 E proj changePlane lor turn wick T X adj proj_add proj_smul proj_zero proj_axis
   time_plane proj_plane restore twice lor_diff wick_plane wick_turn T_plane
   X_plane reflection_time reflection_axis reflection_comm turn_reflect adj_wick adj_proj
   adj_X adj_T adj_adj realLor real_lor turn_add turn_zero turn_adjoint)

variable (d : Axis) (u : Vec)

lemma lor_inverse (z : ℂ) : lor d z (lor d (-z) u) = u := by
  simp only [lor,proj_plane,time_plane,Complex.cosh_neg,Complex.sinh_neg,twice]
  have e := Complex.cosh_sq_sub_sinh_sq z
  convert restore d u using 2
  · linear_combination u 0 * e
  · linear_combination proj d u * e

end SpinGap.Pilot.Pol
