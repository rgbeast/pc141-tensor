module

import PC141EnergyRay
import PC141ScalarSubsystem
import PC141SpinCut
import PC141Shear
import PC141LocalTests
import PC141Ward
import PC141JointTests
import PC141Stability
import PC141Counterexamples
import PC141MassMatching
import PC141SingleTest

/-! Named consumers of the observation, limit and matching results. -/

-- PC141EnergyRay
#print axioms PC141.Observations.Energy.bare
#print axioms PC141.Observations.Energy.physical_ray
#print axioms PC141.Observations.Energy.least

-- PC141ScalarSubsystem
#print axioms PC141.Observations.ScalarModel.subsystem_bounds
#print axioms PC141.Observations.ScalarModel.finite_bounds
#print axioms PC141.Observations.ScalarModel.axioms
#print axioms PC141.Observations.ScalarModel.excited
#print axioms PC141.Observations.ScalarModel.energy
#print axioms PC141.Observations.ScalarModel.physical_ray
#print axioms PC141.Observations.ScalarModel.exact_ray

-- PC141SpinCut
#print axioms PC141.Observations.cut_equivalence
#print axioms PC141.Observations.support_equivalence
#print axioms PC141.Observations.ward_sign
#print axioms PC141.Observations.from_spin
#print axioms PC141.Observations.cut_through_two
#print axioms PC141.Observations.low_to_all
#print axioms PC141.Observations.optimal

-- PC141Shear
#print axioms PC141.Observations.OneRow.exchange_pulses
#print axioms PC141.Observations.OneRow.mixed_diagonal
#print axioms PC141.Observations.OneRow.shear_formula
#print axioms PC141.Observations.OneRow.shear_limit
#print axioms PC141.Observations.OneRow.test_limit
#print axioms PC141.Observations.OneRow.cut_limit
#print axioms PC141.Observations.OneRow.determination
#print axioms PC141.Observations.OneRow.fits_iff
#print axioms PC141.Observations.OneRow.separate
#print axioms PC141.Observations.OneRow.endpoint
#print axioms PC141.Observations.OneRow.gap_at_endpoint
#print axioms PC141.Observations.OneRow.scalar_iff
#print axioms PC141.Observations.OneRow.rational_iff
#print axioms PC141.Observations.OneRow.physical_of_trials
#print axioms PC141.Observations.OneRow.sharp

-- PC141LocalTests
#print axioms PC141.Observations.LocalLaw.spot_iff
#print axioms PC141.Observations.LocalLaw.exists_pair
#print axioms PC141.Observations.LocalLaw.value_iff
#print axioms PC141.Observations.LocalLaw.size
#print axioms PC141.Observations.LocalLaw.residual_iff
#print axioms PC141.Observations.LocalLaw.residual_gap
#print axioms PC141.Observations.LocalLaw.close

-- PC141Ward
#print axioms PC141.Observations.Ward.fixed_iff
#print axioms PC141.Observations.Ward.charge_exact
#print axioms PC141.Observations.Ward.Exact.sparse
#print axioms PC141.Observations.Ward.sparse_gap
#print axioms PC141.Observations.Ward.exact_gap
#print axioms PC141.Observations.Ward.sparse_edges
#print axioms PC141.Observations.Ward.sparse_from_distributions
#print axioms PC141.Observations.Ward.exact_from_distributions
#print axioms PC141.Observations.Ward.pull_inverse
#print axioms PC141.Observations.Ward.same_physical
#print axioms PC141.Observations.Ward.move_gap
#print axioms PC141.Observations.Ward.sparse_every_model
#print axioms PC141.Observations.Ward.exact_every_model
#print axioms PC141.Observations.Ward.sparse_every_edge
#print axioms PC141.Observations.Ward.axis_iff
#print axioms PC141.Observations.Ward.sparse_axis_iff
#print axioms PC141.Observations.Ward.interior_axis

-- PC141JointTests
#print axioms PC141.Observations.Joint.cut_of_bound
#print axioms PC141.Observations.Joint.excited_of_failure
#print axioms PC141.Observations.Joint.excited_iff
#print axioms PC141.Observations.Joint.compare
#print axioms PC141.Observations.Joint.transfer
#print axioms PC141.Observations.Joint.approx_iff
#print axioms PC141.Observations.Joint.reject
#print axioms PC141.Observations.Joint.endpoint

-- PC141Stability
#print axioms PC141.Observations.Stability.cut
#print axioms PC141.Observations.Stability.local_values
#print axioms PC141.Observations.Stability.prescribed
#print axioms PC141.Observations.Stability.genuine
#print axioms PC141.Observations.Stability.full
#print axioms PC141.Observations.Stability.selected
#print axioms PC141.Observations.Stability.fourth
#print axioms PC141.Observations.Stability.fixed

-- PC141Counterexamples
#print axioms PC141.Observations.Examples.stage_weak
#print axioms PC141.Observations.Examples.stage_truncated
#print axioms PC141.Observations.Examples.stage_growing
#print axioms PC141.Observations.Examples.zero_tail
#print axioms PC141.Observations.Examples.free_stage_invalid
#print axioms PC141.Observations.Examples.free_cert
#print axioms PC141.Observations.Examples.stage_conditions
#print axioms PC141.Observations.Examples.free_recovery
#print axioms PC141.Observations.Examples.every_stage
#print axioms PC141.Observations.Examples.interior
#print axioms PC141.Observations.Examples.diagonals
#print axioms PC141.Observations.Examples.incompatible
#print axioms PC141.Observations.Examples.no_unique_limit
#print axioms PC141.Observations.Examples.all_good
#print axioms PC141.Observations.Examples.shrinking_interior
#print axioms PC141.Observations.Examples.no_floor
#print axioms PC141.Observations.Examples.along_good_indices
#print axioms PC141.Observations.Examples.selection_without_floor

-- PC141MassMatching
#print axioms PC141.Observations.MassMatching.span_derivatives
#print axioms PC141.Observations.MassMatching.open_sum
#print axioms PC141.Observations.MassMatching.with_repetitions
#print axioms PC141.Observations.MassMatching.vary_allowed
#print axioms PC141.Observations.MassMatching.simple_lists
#print axioms PC141.Observations.MassMatching.heavy_lists
#print axioms PC141.Observations.MassMatching.matching

-- PC141SingleTest
#print axioms PC141.Observations.SingleWindow.exists_weight
#print axioms PC141.Observations.SingleWindow.Positive.nonneg
#print axioms PC141.Observations.SingleWindow.evaluate
#print axioms PC141.Observations.SingleWindow.detect
#print axioms PC141.Observations.SingleWindow.shear
#print axioms PC141.Observations.SingleWindow.one
#print axioms PC141.Observations.SingleWindow.score_iff
#print axioms PC141.Observations.SingleWindow.score_gap
#print axioms PC141.Observations.SingleWindow.score_limit
#print axioms PC141.Observations.SingleWindow.transfer
#print axioms PC141.Observations.SingleWindow.growing
#print axioms PC141.Observations.SingleWindow.square_pos
#print axioms PC141.Observations.SingleWindow.value_pos
#print axioms PC141.Observations.SingleWindow.quadratic_apply
#print axioms PC141.Observations.SingleWindow.local_entry_apply
#print axioms PC141.Observations.SingleWindow.diagnostic_apply
#print axioms PC141.Observations.SingleWindow.positive
#print axioms PC141.Observations.SingleWindow.linear_iff
#print axioms PC141.Observations.SingleWindow.expose
#print axioms PC141.Observations.SingleWindow.linear_limit
#print axioms PC141.Observations.SingleWindow.liminf
#print axioms PC141.Observations.SingleWindow.phases
