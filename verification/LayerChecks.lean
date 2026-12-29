import Lean

/-! Retain the endpoint and transitive dependency tests of the eighteen archived
PC-141 layers. Each namespace corresponds to a Replay.lean in the original
distribution. The joint replay supplies the checks on a single fresh kernel. -/

open Lean

namespace LayerChecks

structure Checks where
  known : Name → IO Unit
  proof : Name → IO Unit
  path : Name → List Name → List Name → IO Unit

namespace YmSpinTwo

def verify (g : Checks) : IO Unit := do
  for n in [`SpinGap.Theory.mass_gap, `SpinGap.Theory.operator_gap,
      `SpinGap.Theory.hamiltonian_bottom, `SpinGap.Theory.two_sided,
      `SpinGap.Theory.one_component, `SpinGap.Theory.direct_probe,
      `SpinGap.Theory.kl_gap, `SpinGap.Theory.kl_direct, `SpinGap.Theory.kl_exact,
      `SpinGap.Theory.shear_point, `SpinGap.Theory.shear_rest, `SpinGap.Theory.shear_gap,
      `SpinGap.Theory.packet_gap, `SpinGap.Theory.packet_exact, `SpinGap.Theory.window_criterion,
      `SpinGap.Theory.sharp_window, `SpinGap.Theory.fixed_shear, `SpinGap.Theory.uniform_scale_iff,
      `SpinGap.Theory.transfer_gap, `SpinGap.Theory.full_spectra,
      `SpinGap.Theory.contraction_iff, `SpinGap.Theory.local_gap, `SpinGap.Theory.charge_gap,
      `SpinGap.Theory.compact_shear, `SpinGap.Theory.approximate_shear,
      `SpinGap.Theory.positions_gap, `SpinGap.Theory.approximate_positions, `SpinGap.Theory.two_positions,
      `SpinGap.Theory.one_point, `SpinGap.Theory.point_gap,
      `SpinGap.Theory.momentum_gap] do
    g.known n

end YmSpinTwo

namespace WightmanPilot

def required : List Name := [
  `SpinGap.Theory.operator_gap,
  `SpinGap.Pilot.Action.pushforward,
  `SpinGap.Pilot.PVM.covariance,
  `SpinGap.Pilot.Last.Data.original_law,
  `SpinGap.Pilot.Last.Data.original_covariance,
  `SpinGap.Pilot.lawCovariance,
  `SpinGap.Pilot.StressInput.covariance,
  `SpinGap.Pilot.Generator.graph,
  `SpinGap.Pilot.Null.relation,
  `SpinGap.Pilot.Wightman.StressTensor.law,
  `SpinGap.Pilot.Wightman.StressTensor.invariant,
  `SpinGap.Pilot.Wightman.StressTensor.single,
  `SpinGap.Pilot.Wightman.StressTensor.continuation,
  `SpinGap.Pilot.Wightman.StressTensor.punctured,
  `SpinGap.Pilot.Wightman.StressTensor.axes,
  `SpinGap.Pilot.Wightman.StressTensor.time,
  `SpinGap.Pilot.Wightman.StressTensor.space,
  `SpinGap.Pilot.Wightman.StressTensor.agreement,
  `SpinGap.Pilot.Wightman.StressTensor.word_axes,
  `SpinGap.Pilot.Wightman.StressTensor.fromWords_time,
  `SpinGap.Pilot.Wightman.StressTensor.fromWords_space,
  `SpinGap.Pilot.Wightman.StressTensor.word_criterion,
  `SpinGap.Pilot.Wightman.StressTensor.word_projection,
  `SpinGap.Pilot.Wightman.StressTensor.word_rate,
  `SpinGap.Pilot.Wightman.System.support,
  `SpinGap.Pilot.Wightman.System.Generators.patch_total,
  `SpinGap.Pilot.Wightman.System.holomorphic,
  `SpinGap.Pilot.Wightman.System.time_shift,
  `SpinGap.Pilot.Wightman.System.spatial_shift,
  `SpinGap.Pilot.Wightman.System.gram,
  `SpinGap.Pilot.Wightman.Multiplet.quarter,
  `SpinGap.Pilot.Wightman.Multiplet.overlap,
  `SpinGap.Pilot.Wightman.Multiplet.time_positive,
  `SpinGap.Pilot.Wightman.Multiplet.space_positive,
  `SpinGap.Pilot.Wightman.StressTensor.Insertions.word_gap,
  `SpinGap.Pilot.Wightman.StressTensor.Insertions.gap_mass,
  `SpinGap.Pilot.Wightman.StressTensor.Insertions.two_sided,
  `SpinGap.Pilot.Check.inverse_fails,
  `SpinGap.Pilot.Check.wrong_reflection,
  `SpinGap.Pilot.Check.normalization]

def verify (g : Checks) : IO Unit := do
  for n in required do g.proof n

end WightmanPilot

namespace Multipoint

def required : List Name := [
  `SpinGap.Pilot.Wightman.FieldsOn.theorem_one,
  `SpinGap.Pilot.Wightman.FieldsOn.inequality_two,
  `SpinGap.Pilot.Wightman.Multiplet.panel_profile,
  `SpinGap.Pilot.Wightman.Multiplet.RealTest.derivative,
  `SpinGap.Pilot.Wightman.Multiplet.RealTest.integrable,
  `SpinGap.Pilot.Wightman.Multiplet.equation_one_iff,
  `SpinGap.Pilot.Multi.absolute_integral,
  `SpinGap.Pilot.Wightman.Multiplet.EquationOne.ward,
  `SpinGap.Pilot.Wightman.Multiplet.RealTest.heat,
  `SpinGap.Pilot.Wightman.Multiplet.RealTest.exists_cut,
  `SpinGap.Pilot.Wightman.Multiplet.RealTest.unique,
  `SpinGap.Theory.operator_gap,
  `SpinGap.Pilot.Wightman.StressTensor.law,
  `SpinGap.Pilot.Wightman.System.Generators.patch_total,
  `SpinGap.Pilot.Wightman.Multiplet.charts_agree,
  `SpinGap.Pilot.Wightman.Multiplet.schwinger_analytic,
  `SpinGap.Pilot.Wightman.Multiplet.schwinger_rotate,
  `SpinGap.Pilot.Wightman.Multiplet.Contains.conserved,
  `SpinGap.Pilot.Wightman.Multiplet.Contains.temporal,
  `SpinGap.Pilot.Wightman.Multiplet.minus_derivative,
  `SpinGap.Pilot.Wightman.Multiplet.Ward.mass_gap,
  `SpinGap.Pilot.Wightman.Multiplet.Ward.two_sided,
  `SpinGap.Pilot.Wightman.Multiplet.SparseWard.mass_gap,
  `SpinGap.Pilot.Wightman.FieldsOn.strong,
  `SpinGap.Pilot.Wightman.FieldsOn.CompactStress.null_iff,
  `SpinGap.Pilot.Wightman.FieldsOn.mass_gap,
  `SpinGap.Pilot.Wightman.FieldsOn.projection_gap,
  `SpinGap.Pilot.Wightman.FieldsOn.joint_gap,
  `SpinGap.Pilot.Wightman.FieldsOn.two_sided,
  `SpinGap.Pilot.Wightman.FieldsOn.sparse_two_sided,
  `SpinGap.Pilot.Multi.finite_kernel,
  `SpinGap.Pilot.Multi.weak_word,
  `SpinGap.Pilot.Multi.free_overlap,
  `SpinGap.Pilot.Multi.Examples.cyclic_reading,
  `SpinGap.Pilot.Multi.Examples.different_ties,
  `SpinGap.Pilot.Wightman.Multiplet.double,
  `SpinGap.Pilot.Wightman.Multiplet.os_gram,
  `SpinGap.Pilot.Wightman.Multiplet.Contains.time_profile,
  `SpinGap.Pilot.Wightman.Multiplet.Contains.curl_reading,
  `SpinGap.Pilot.Wightman.Multiplet.Contains.flux_unique,
  `SpinGap.Pilot.Wightman.FieldsOn.separated,
  `SpinGap.Pilot.Wightman.FieldsOn.same_words,
  `SpinGap.Pilot.Wightman.FieldsOn.CompactStress.support,
  `SpinGap.Pilot.Wightman.FieldsOn.transfer_gap]

def oldInputs : List Name := [
  `SpinGap.Pilot.Wightman.StressTensor.Insertions,
  `SpinGap.Pilot.Wightman.StressTensor.InsertionData,
  `SpinGap.Pilot.StressInput.Remaining]

def steps : List Name := [
  `SpinGap.Pilot.Wightman.FieldsOn.strong,
  `SpinGap.Pilot.Wightman.FieldsOn.separated,
  `SpinGap.Pilot.Wightman.Multiplet.charts_agree,
  `SpinGap.Pilot.Wightman.Multiplet.Contains.temporal,
  `SpinGap.Pilot.Wightman.Multiplet.Contains.wordSpatial,
  `SpinGap.Pilot.Wightman.Multiplet.Contains.conserved,
  `SpinGap.Pilot.Wightman.Multiplet.minus_derivative,
  `SpinGap.Pilot.Wightman.System.Generators.patch_total,
  `SpinGap.Theory.operator_gap]

def verify (g : Checks) : IO Unit := do
  for n in required do g.proof n
  for n in oldInputs ++ steps do g.known n
  g.path `SpinGap.Pilot.Wightman.FieldsOn.mass_gap steps oldInputs
  g.path `SpinGap.Pilot.Wightman.FieldsOn.theorem_one
    ([`SpinGap.Pilot.Wightman.Multiplet.EquationOne.ward,
      `SpinGap.Pilot.Wightman.Multiplet.panel_profile, `SpinGap.Pilot.Multi.absolute_integral,
      `SpinGap.Pilot.Wightman.FieldsOn.CompactStress.null_iff] ++ steps) oldInputs

end Multipoint

namespace Charge

def goals : List Name := [
  `SpinGap.Pilot.Wightman.FieldsOn.charge_strips,
  `SpinGap.Pilot.Wightman.FieldsOn.charge_rim,
  `SpinGap.Pilot.Wightman.FieldsOn.charge_integral,
  `SpinGap.Pilot.ChargeBoundary.GoodWidth.rim_formula,
  `SpinGap.Pilot.ChargeBoundary.OnStrip.axial,
  `SpinGap.Pilot.ChargeBoundary.Common.limit,
  `SpinGap.Pilot.Wightman.FieldsOn.weak_jump_from_charge,
  `SpinGap.Pilot.Wightman.FieldsOn.CompactStress.LocalTime.restrict,
  `SpinGap.Pilot.ChargeBoundary.TimeRule.jump,
  `SpinGap.Pilot.ChargeBoundary.LocalRule.weak,
  `SpinGap.Pilot.ChargeBoundary.MatrixRule.lift,
  `SpinGap.Pilot.ChargeBoundary.weak_jump,
  `SpinGap.Pilot.ChargeBoundary.reading_limit,
  `SpinGap.Pilot.ChargeBoundary.split_limit,
  `SpinGap.Pilot.ChargeBoundary.varying_limit]

def isolated : List Name := [
  `SpinGap.Pilot.Wightman.FieldsOn.weak_jump_from_charge,
  `SpinGap.Pilot.ChargeBoundary.TimeRule.jump]

def used : List Name := [
  `SpinGap.Pilot.ChargeBoundary.LocalRule.matrix,
  `SpinGap.Pilot.ChargeBoundary.MatrixRule.lift,
  `SpinGap.Pilot.ChargeBoundary.frame_zero,
  `SpinGap.Pilot.ChargeBoundary.multiply_limit,
  `SpinGap.Pilot.ChargeBoundary.reading_limit,
  `SpinGap.Pilot.ChargeBoundary.split_limit,
  `SpinGap.Pilot.ChargeBoundary.remainder_limit,
  `SpinGap.Pilot.ChargeBoundary.weak_jump,
  `SpinGap.Pilot.ChargeBoundary.derivative,
  `SpinGap.Pilot.ChargeBoundary.coords_volume]

def excluded : List Name := [
  `SpinGap.Charge.Slice.identity,
  `SpinGap.Theory.operator_gap,
  `SpinGap.Pilot.Wightman.StressTensor.Insertions,
  `SpinGap.Pilot.Wightman.StressTensor.InsertionData,
  `SpinGap.Pilot.Wightman.Multiplet.EquationOne,
  `SpinGap.Pilot.Wightman.FieldsOn.theorem_one]

def rimSteps : List Name := [
  `SpinGap.Pilot.ChargeBoundary.average_deriv,
  `SpinGap.Pilot.ChargeBoundary.GoodWidth.hol,
  `SpinGap.Pilot.ChargeBoundary.GoodWidth.parts,
  `SpinGap.Pilot.ChargeBoundary.conserved_matrix,
  `SpinGap.Pilot.ChargeBoundary.symbol_word,
  `SpinGap.Pilot.ChargeBoundary.GoodWidth.rim_formula,
  `SpinGap.Pilot.ChargeBoundary.Common.limit,
  `SpinGap.Pilot.ChargeBoundary.OnStrip.axial,
  `SpinGap.Charge.Slice.identity]

def verify (g : Checks) : IO Unit := do
  for n in goals do g.proof n
  for n in used ++ rimSteps ++ excluded do g.known n
  for n in isolated do g.path n used excluded
  g.path `SpinGap.Pilot.Wightman.FieldsOn.charge_integral
    (rimSteps ++ used) (excluded.erase `SpinGap.Charge.Slice.identity)

end Charge

namespace Ward

def goals : List Name := [
  `SpinGap.Pilot.Wightman.FieldsOn.proposition_one_b,
  `SpinGap.Pilot.Wightman.FieldsOn.theorem_one_charge,
  `SpinGap.Pilot.Wightman.FieldsOn.inequality_two_charge,
  `SpinGap.Pilot.Wightman.FieldsOn.proposition_one_b_vacuum,
  `SpinGap.Pilot.Wightman.FieldsOn.theorem_one_vacuum,
  `SpinGap.Pilot.Wightman.FieldsOn.inequality_two_vacuum,
  `SpinGap.Pilot.Wightman.FieldsOn.scalar_charge_iff,
  `SpinGap.Pilot.Wightman.FieldsOn.prescribed_vacuum_iff,
  `SpinGap.Pilot.Wightman.FieldsOn.vacuum_iff,
  `SpinGap.Pilot.Wightman.FieldsOn.implements_of_vacuum,
  `SpinGap.Pilot.Wightman.FieldsOn.CompactStress.one_test_iff,
  `SpinGap.Pilot.Wightman.FieldsOn.CompactStress.time_independent,
  `SpinGap.Pilot.Wightman.FieldsOn.CompactStress.space_independent,
  `SpinGap.Pilot.Wightman.FieldsOn.signed_derivative,
  `SpinGap.Pilot.Wightman.FieldsOn.profile_ward,
  `SpinGap.Pilot.Wightman.FieldsOn.pair_derivative,
  `SpinGap.Pilot.Wightman.FieldsOn.configuration_ward,
  `SpinGap.Pilot.Wightman.FieldsOn.separated_ward,
  `SpinGap.Pilot.Wightman.FieldsOn.ordered_ward,
  `SpinGap.Pilot.Wightman.FieldsOn.event_flux,
  `SpinGap.Pilot.Wightman.FieldsOn.charge_ordered,
  `SpinGap.Pilot.ChargeBoundary.average_flux,
  `SpinGap.Pilot.ChargeBoundary.vertical_integral,
  `SpinGap.Pilot.ChargeBoundary.vertical_slice,
  `SpinGap.Pilot.ChargeBoundary.response_axis,
  `SpinGap.Pilot.ChargeBoundary.rim_common,
  `SpinGap.Pilot.ChargeBoundary.component_axis,
  `SpinGap.Pilot.ChargeBoundary.imaginary_form,
  `SpinGap.Diagonal.Resolution.heat_strong]

def used : List Name := [
  `SpinGap.Pilot.ChargeBoundary.LocalRule.matrix,
  `SpinGap.Pilot.ChargeBoundary.MatrixRule.lift,
  `SpinGap.Pilot.ChargeBoundary.frame_zero,
  `SpinGap.Pilot.ChargeBoundary.multiply_limit,
  `SpinGap.Pilot.ChargeBoundary.reading_limit,
  `SpinGap.Pilot.ChargeBoundary.split_limit,
  `SpinGap.Pilot.ChargeBoundary.remainder_limit,
  `SpinGap.Pilot.ChargeBoundary.weak_jump,
  `SpinGap.Pilot.ChargeBoundary.derivative,
  `SpinGap.Pilot.ChargeBoundary.coords_volume]

def rimSteps : List Name := [
  `SpinGap.Pilot.ChargeBoundary.average_deriv,
  `SpinGap.Pilot.ChargeBoundary.GoodWidth.hol,
  `SpinGap.Pilot.ChargeBoundary.GoodWidth.parts,
  `SpinGap.Pilot.ChargeBoundary.conserved_matrix,
  `SpinGap.Pilot.ChargeBoundary.symbol_word,
  `SpinGap.Pilot.ChargeBoundary.GoodWidth.rim_formula,
  `SpinGap.Pilot.ChargeBoundary.Common.limit,
  `SpinGap.Pilot.ChargeBoundary.OnStrip.axial,
  `SpinGap.Charge.Slice.identity]

def analyticSteps : List Name := [
  `SpinGap.Pilot.Wightman.FieldsOn.signed_derivative,
  `SpinGap.Pilot.Wightman.FieldsOn.profile_ward,
  `SpinGap.Pilot.Wightman.FieldsOn.pair_derivative,
  `SpinGap.Pilot.Wightman.FieldsOn.configuration_ward,
  `SpinGap.Pilot.Wightman.FieldsOn.separated_ward,
  `SpinGap.Pilot.Wightman.FieldsOn.ordered_ward,
  `SpinGap.Pilot.Wightman.FieldsOn.event_flux,
  `SpinGap.Pilot.Wightman.FieldsOn.charge_ordered,
  `SpinGap.Pilot.ChargeBoundary.average_flux,
  `SpinGap.Pilot.ChargeBoundary.vertical_integral,
  `SpinGap.Pilot.ChargeBoundary.vertical_slice,
  `SpinGap.Pilot.ChargeBoundary.response_axis,
  `SpinGap.Pilot.ChargeBoundary.rim_common,
  `SpinGap.Pilot.ChargeBoundary.rim_of_euclidean,
  `SpinGap.Pilot.ChargeBoundary.component_axis,
  `SpinGap.Pilot.ChargeBoundary.imaginary_form,
  `SpinGap.Pilot.ChargeBoundary.wick_space,
  `SpinGap.Pilot.ChargeBoundary.wick_zero,
  `SpinGap.Pilot.ChargeBoundary.assemble_flux,
  `SpinGap.Pilot.ChargeBoundary.flux_continuous,
  `SpinGap.Diagonal.Resolution.heat_strong]

def scalarSteps : List Name := [
  `SpinGap.Pilot.Wightman.FieldsOn.proposition_one_b,
  `SpinGap.Pilot.Wightman.FieldsOn.scalar_generators,
  `SpinGap.Pilot.Wightman.FieldsOn.implements_of_vacuum,
  `SpinGap.Pilot.Wightman.FieldsOn.polynomial_ext,
  `SpinGap.Pilot.Wightman.FieldsOn.charge_adjoint,
  `SpinGap.Pilot.Wightman.FieldsOn.CompactStress.time_independent,
  `SpinGap.Pilot.Wightman.FieldsOn.CompactStress.space_independent,
  `SpinGap.Pilot.ChargeBoundary.primitive_difference]

def excluded : List Name := [
  `SpinGap.Theory.operator_gap,
  `SpinGap.Pilot.Wightman.StressTensor.Insertions,
  `SpinGap.Pilot.Wightman.StressTensor.InsertionData,
  `SpinGap.Pilot.Wightman.Multiplet.EquationOne.ward,
  `SpinGap.Pilot.Wightman.FieldsOn.theorem_one,
  `SpinGap.Pilot.Wightman.FieldsOn.inequality_two]

def verify (g : Checks) : IO Unit := do
  for n in goals do g.proof n
  for n in used ++ rimSteps ++ analyticSteps ++ scalarSteps ++ excluded do
    g.known n
  let eqn := `SpinGap.Pilot.Wightman.FieldsOn.proposition_one_b
  let vac := `SpinGap.Pilot.Wightman.FieldsOn.proposition_one_b_vacuum
  let steps := used ++ rimSteps ++ analyticSteps
  g.path eqn steps excluded
  g.path vac (scalarSteps ++ steps) excluded
  g.path `SpinGap.Pilot.Wightman.FieldsOn.prescribed_vacuum_iff
    [`SpinGap.Pilot.Wightman.FieldsOn.implements_of_vacuum,`SpinGap.Pilot.Wightman.FieldsOn.CompactStress.time_independent,
     `SpinGap.Pilot.Wightman.FieldsOn.CompactStress.space_independent] (eqn :: excluded)
  for (n,via) in [(`SpinGap.Pilot.Wightman.FieldsOn.theorem_one_charge,eqn),
                  (`SpinGap.Pilot.Wightman.FieldsOn.theorem_one_vacuum,vac)] do
    g.path n [via,`SpinGap.Pilot.Wightman.FieldsOn.theorem_one,`SpinGap.Theory.operator_gap] []
  for (n,via) in [(`SpinGap.Pilot.Wightman.FieldsOn.inequality_two_charge,eqn),
                  (`SpinGap.Pilot.Wightman.FieldsOn.inequality_two_vacuum,vac)] do
    g.path n [via,`SpinGap.Pilot.Wightman.FieldsOn.inequality_two] []

end Ward

namespace Spectral

def goals : List Name := [
  `SpinGap.Pilot.Last.Bochner.Regular.bochner,
  `SpinGap.Pilot.Last.Bochner.Regular.total,
  `SpinGap.Pilot.Last.Bochner.Regular.spectral_zero_iff,
  `SpinGap.Pilot.Last.Bochner.Regular.compact_eval,
  `SpinGap.Pilot.Last.Bochner.Regular.average_limit,
  `SpinGap.Pilot.Last.Bochner.Regular.square,
  `SpinGap.Pilot.Last.Bochner.Regular.positive,
  `SpinGap.Pilot.Last.Bochner.Positive.represents,
  `SpinGap.Pilot.Last.Bochner.Positive.add_disjoint,
  `SpinGap.Pilot.Last.Bochner.correlation,
  `SpinGap.Pilot.Last.weighted_inversion,
  `SpinGap.Pilot.Last.weighted_eq,
  `SpinGap.Pilot.Last.modes_total,
  `SpinGap.Pilot.Last.gram_embed,
  `SpinGap.Pilot.Last.Law.cross_wave,
  `SpinGap.Pilot.Last.Law.restricted,
  `SpinGap.Pilot.Last.Law.cut_inter,
  `SpinGap.Pilot.Last.Law.cut_sum,
  `SpinGap.Pilot.Last.ScalarLaws.multiply,
  `SpinGap.Pilot.Last.ScalarLaws.canonical,
  `SpinGap.Pilot.Last.Total.regular,
  `SpinGap.Pilot.Last.Clusters.unique,
  `SpinGap.Pilot.Last.VacuumTests.excluded,
  `SpinGap.Pilot.Last.VacuumTests.unique_measure,
  `SpinGap.Pilot.Wightman.FieldsOn.CompactStress.probe_coefficient,
  `SpinGap.Pilot.Wightman.FieldsOn.threshold_spin,
  `SpinGap.Pilot.Wightman.FieldsOn.theorem_one_scalar,
  `SpinGap.Pilot.Wightman.FieldsOn.scalar_exclusion,
  `SpinGap.Pilot.Last.Law.mixed_zero,
  `SpinGap.Pilot.Last.VacuumTests.mixed,
  `SpinGap.Pilot.Wightman.FieldsOn.scalar_mixed_exclusion,
  `SpinGap.Pilot.Wightman.FieldsOn.probe_support,
  `SpinGap.Pilot.Wightman.FieldsOn.energy_tests,
  `SpinGap.Pilot.Wightman.FieldsOn.inequality_two_scalar]

def integralSteps : List Name := [
  `SpinGap.Pilot.Last.Bochner.Regular.compact_eval,
  `SpinGap.Pilot.Last.Bochner.Regular.average_limit,
  `SpinGap.Pilot.Last.Bochner.Regular.square,
  `SpinGap.Pilot.Last.Bochner.Regular.positive,
  `SpinGap.Pilot.Last.Bochner.Positive.represents,
  `SpinGap.Pilot.Last.Bochner.Positive.add_disjoint,
  `SpinGap.Pilot.Last.Bochner.correlation]

def jointSteps : List Name := [
  `SpinGap.Pilot.Last.weighted_inversion,
  `SpinGap.Pilot.Last.weighted_eq,
  `SpinGap.Pilot.Last.modes_total,
  `SpinGap.Pilot.Last.gram_embed,
  `SpinGap.Pilot.Last.Law.cross_wave,
  `SpinGap.Pilot.Last.Law.restricted,
  `SpinGap.Pilot.Last.Law.cut_inter,
  `SpinGap.Pilot.Last.Law.cut_sum,
  `SpinGap.Pilot.Last.ScalarLaws.multiply]

def spectrumSteps : List Name := [
  `SpinGap.Pilot.Last.ScalarLaws.joint,
  `SpinGap.Pilot.Last.Bochner.Regular.bochner,
  `SpinGap.Pilot.Last.VacuumTests.data,
  `SpinGap.Pilot.Last.Clusters.unique,
  `SpinGap.Pilot.Last.Total.regular,
  `SpinGap.Pilot.Wightman.FieldsOn.proposition_one_b_vacuum,
  `SpinGap.Pilot.Wightman.FieldsOn.proposition_one_b,
  `SpinGap.Pilot.Wightman.FieldsOn.CompactStress.probe_coefficient,
  `SpinGap.Pilot.Last.Bochner.Regular.spectral_zero_iff]

def excluded : List Name := [
  `SpinGap.Pilot.Wightman.FieldsOn.proposition_one_b,
  `SpinGap.Pilot.Wightman.FieldsOn.theorem_one,
  `SpinGap.Pilot.Wightman.FieldsOn.theorem_one_scalar,
  `SpinGap.Pilot.Wightman.FieldsOn.inequality_two_scalar,
  `SpinGap.Theory.operator_gap]

def verify (g : Checks) : IO Unit := do
  for n in goals do g.proof n
  for n in integralSteps ++ jointSteps ++ spectrumSteps ++ excluded do
    g.known n
  g.path `SpinGap.Pilot.Last.Bochner.Regular.bochner integralSteps
    (`SpinGap.Pilot.Last.ScalarLaws.joint :: excluded)
  g.path `SpinGap.Pilot.Last.ScalarLaws.joint jointSteps
    (`SpinGap.Pilot.Last.Bochner.Regular.bochner :: excluded)
  g.path `SpinGap.Pilot.Last.VacuumTests.data
    ([`SpinGap.Pilot.Last.ScalarLaws.joint,`SpinGap.Pilot.Last.Bochner.Regular.bochner,
      `SpinGap.Pilot.Last.Clusters.unique,`SpinGap.Pilot.Last.Total.regular,
      `SpinGap.Pilot.Last.Bochner.Regular.spectral_zero_iff] ++ integralSteps ++ jointSteps) excluded
  for n in [`SpinGap.Pilot.Wightman.FieldsOn.theorem_one_scalar,
            `SpinGap.Pilot.Wightman.FieldsOn.inequality_two_scalar,
            `SpinGap.Pilot.Wightman.FieldsOn.scalar_mixed_exclusion] do
    g.path n (spectrumSteps ++ integralSteps ++ jointSteps) []
  g.path `SpinGap.Pilot.Wightman.FieldsOn.scalar_mixed_exclusion
    [`SpinGap.Pilot.Last.Law.mixed_zero,`SpinGap.Pilot.Wightman.FieldsOn.theorem_one_scalar,
     `SpinGap.Theory.operator_gap] []
  g.path `SpinGap.Pilot.Wightman.FieldsOn.inequality_two_scalar
    [`SpinGap.Pilot.Wightman.FieldsOn.energy_tests,`SpinGap.Pilot.Wightman.FieldsOn.probe_support,
     `SpinGap.Theory.two_sided] []

end Spectral

namespace Reconstruction

def goals : List Name := [
  `SpinGap.Pilot.Reconstruction.KernelPositive.exists_cyclic,
  `SpinGap.Pilot.Reconstruction.KernelPositive.hermitian,
  `SpinGap.Pilot.Reconstruction.singles_total,
  `SpinGap.Pilot.Reconstruction.Functionals.adjoint,
  `SpinGap.Pilot.Reconstruction.Functionals.tempered,
  `SpinGap.Pilot.Reconstruction.Cyclic.implement,
  `SpinGap.Pilot.Reconstruction.Cyclic.operator_read,
  `SpinGap.Pilot.Reconstruction.Cyclic.adjoint,
  `SpinGap.Pilot.Reconstruction.Cyclic.locality,
  `SpinGap.Pilot.Reconstruction.Cyclic.recover,
  `SpinGap.Pilot.Reconstruction.shift_value,
  `SpinGap.Pilot.Reconstruction.shift_continuous,
  `SpinGap.Pilot.Reconstruction.Functionals.continuous_block,
  `SpinGap.Pilot.Reconstruction.Functionals.Covariant.gram,
  `SpinGap.Pilot.Reconstruction.Cyclic.implements,
  `SpinGap.Pilot.Reconstruction.Cyclic.onto,
  `SpinGap.Pilot.Reconstruction.Cyclic.tests,
  `SpinGap.Pilot.Reconstruction.Cyclic.vacuum_words,
  `SpinGap.Pilot.Reconstruction.Cyclic.symmetric,
  `SpinGap.Pilot.Reconstruction.Cyclic.conserved,
  `SpinGap.Pilot.Reconstruction.Cyclic.excited,
  `SpinGap.Pilot.Reconstruction.Cyclic.proposition_one_b,
  `SpinGap.Pilot.Reconstruction.Cyclic.theorem_one,
  `SpinGap.Pilot.Reconstruction.Cyclic.inequality_two,
  `SpinGap.Pilot.Reconstruction.Functionals.theorem_one,
  `SpinGap.Pilot.Reconstruction.Functionals.inequality_two,
  `SpinGap.Pilot.Reconstruction.Cyclic.unitary,
  `SpinGap.Pilot.Reconstruction.Cyclic.intertwines_field,
  `SpinGap.Pilot.Reconstruction.Cyclic.intertwines_motion,
  `SpinGap.Pilot.Reconstruction.Cyclic.intertwines_projection,
  `SpinGap.Pilot.Reconstruction.Cyclic.intertwines_generator,
  `SpinGap.Pilot.Reconstruction.Original.positive,
  `SpinGap.Pilot.Reconstruction.Original.fields_agree,
  `SpinGap.Pilot.Reconstruction.Original.forward,
  `SpinGap.Pilot.Reconstruction.Original.projections_agree,
  `SpinGap.Pilot.Reconstruction.Original.generator_agrees,
  `SpinGap.Pilot.Reconstruction.Functionals.recovers,
  `SpinGap.Pilot.Reconstruction.Functionals.ward,
  `SpinGap.Pilot.Reconstruction.Functionals.spin_test,
  `SpinGap.Pilot.Reconstruction.Functionals.operator_gap,
  `SpinGap.Pilot.Reconstruction.Functionals.operator_edges]

def gramSteps : List Name := [
  `SpinGap.Pilot.Reconstruction.KernelPositive.hermitian,
  `SpinGap.Pilot.Reconstruction.KernelPositive.core,
  `SpinGap.Pilot.Reconstruction.KernelPositive.realize,
  `SpinGap.Pilot.Reconstruction.singles_total]

def operatorSteps : List Name := [
  `SpinGap.Pilot.Reconstruction.Cyclic.implement,
  `SpinGap.Pilot.Reconstruction.Cyclic.operator_read,
  `SpinGap.Pilot.Reconstruction.Cyclic.adjoint,
  `SpinGap.Pilot.Reconstruction.Cyclic.locality,
  `SpinGap.Pilot.Reconstruction.Cyclic.recover,
  `SpinGap.Pilot.Reconstruction.shift_continuous,
  `SpinGap.Pilot.Reconstruction.Functionals.continuous_block,
  `SpinGap.Pilot.Reconstruction.Functionals.Covariant.gram,
  `SpinGap.Pilot.Reconstruction.Cyclic.implements,
  `SpinGap.Pilot.Reconstruction.Cyclic.covariance,
  `SpinGap.Pilot.Reconstruction.Cyclic.tests,
  `SpinGap.Pilot.Reconstruction.Cyclic.fields,
  `SpinGap.Pilot.Last.VacuumTests.data,
  `SpinGap.Pilot.Last.Bochner.Regular.bochner,
  `SpinGap.Pilot.Last.ScalarLaws.joint]

def tensorSteps : List Name := [
  `SpinGap.Pilot.Reconstruction.Cyclic.symmetric,
  `SpinGap.Pilot.Reconstruction.Cyclic.conserved,
  `SpinGap.Pilot.Reconstruction.Cyclic.components,
  `SpinGap.Pilot.Reconstruction.Cyclic.stress,
  `SpinGap.Pilot.Wightman.FieldsOn.proposition_one_b_vacuum,
  `SpinGap.Pilot.Wightman.FieldsOn.proposition_one_b]

def excluded : List Name := [
  `SpinGap.Pilot.Wightman.FieldsOn.theorem_one,
  `SpinGap.Pilot.Wightman.FieldsOn.theorem_one_scalar,
  `SpinGap.Pilot.Wightman.FieldsOn.inequality_two_scalar,
  `SpinGap.Theory.operator_gap,
  `SpinGap.Theory.two_sided,
  `SpinGap.Pilot.Reconstruction.Functionals.operator_gap,
  `SpinGap.Pilot.Reconstruction.Functionals.operator_edges]

def verify (g : Checks) : IO Unit := do
  for n in goals do g.proof n
  for n in gramSteps ++ operatorSteps ++ tensorSteps ++ excluded do
    g.known n
  g.path `SpinGap.Pilot.Reconstruction.Functionals.recovers
    (gramSteps ++ operatorSteps)
    ([`SpinGap.Pilot.Wightman.FieldsOn.proposition_one_b,`SpinGap.Pilot.Reconstruction.Cyclic.stress] ++ excluded)
  g.path `SpinGap.Pilot.Reconstruction.Functionals.ward
    (gramSteps ++ operatorSteps ++ tensorSteps) excluded
  for (n,k) in [(`SpinGap.Pilot.Reconstruction.Functionals.theorem_one,
                 `SpinGap.Pilot.Wightman.FieldsOn.scalar_mixed_exclusion),
                (`SpinGap.Pilot.Reconstruction.Functionals.operator_gap,
                 `SpinGap.Pilot.Wightman.FieldsOn.theorem_one_scalar),
                (`SpinGap.Pilot.Reconstruction.Functionals.inequality_two,
                 `SpinGap.Pilot.Wightman.FieldsOn.inequality_two_scalar),
                (`SpinGap.Pilot.Reconstruction.Functionals.operator_edges,
                 `SpinGap.Pilot.Wightman.FieldsOn.inequality_two_scalar)] do
    g.path n (k :: gramSteps ++ operatorSteps ++ tensorSteps) []
  g.path `SpinGap.Pilot.Reconstruction.Cyclic.intertwines_projection
    [`SpinGap.Pilot.Reconstruction.Cyclic.unitary,`SpinGap.Pilot.Last.weighted_eq] excluded
  g.path `SpinGap.Pilot.Reconstruction.Cyclic.intertwines_generator
    [`SpinGap.Pilot.Reconstruction.Cyclic.unitary,`SpinGap.Pilot.Reconstruction.Cyclic.transport_graph] excluded
  g.path `SpinGap.Pilot.Reconstruction.Original.projections_agree
    [`SpinGap.Pilot.Reconstruction.Original.positive,
     `SpinGap.Pilot.Last.VacuumTests.unique_measure] excluded

end Reconstruction

namespace Cluster

def goals : List Name := [
  `SpinGap.Pilot.Cluster.direct,
  `SpinGap.Pilot.Cluster.reversed,
  `SpinGap.Pilot.Cluster.smooth_limit,
  `SpinGap.Pilot.Cluster.uniform,
  `SpinGap.Pilot.Cluster.positive_tests,
  `SpinGap.Pilot.Cluster.off_origin,
  `SpinGap.Pilot.Cluster.fixed_limit,
  `SpinGap.Pilot.Cluster.simple_limit,
  `SpinGap.Pilot.Cluster.vacuum_cut,
  `SpinGap.Pilot.Cluster.Escapes.separate,
  `SpinGap.Pilot.Cluster.ray_escapes,
  `SpinGap.Pilot.Cluster.swap_blocks,
  `SpinGap.Pilot.Cluster.WordSystem.exchange,
  `SpinGap.Pilot.Cluster.WordSystem.compact_limit,
  `SpinGap.Pilot.Cluster.vary_continuous,
  `SpinGap.Pilot.Cluster.span_extend,
  `SpinGap.Pilot.Cluster.WordSystem.limit,
  `SpinGap.Pilot.Cluster.WordSystem.diagonal_iff,
  `SpinGap.Pilot.Cluster.WordSystem.factorization,
  `SpinGap.Pilot.Cluster.average_limit,
  `SpinGap.Pilot.Cluster.WordSystem.mean_iff,
  `SpinGap.Pilot.Cluster.WordSystem.sparse_iff,
  `SpinGap.Pilot.Cluster.WordSystem.all_sequences,
  `SpinGap.Pilot.Cluster.WordSystem.some_iff,
  `SpinGap.Pilot.Cluster.Basic.equivalent,
  `SpinGap.Pilot.Cluster.Basic.cluster,
  `SpinGap.Pilot.Cluster.Basic.gap,
  `SpinGap.Pilot.Cluster.Basic.edges,
  `SpinGap.Pilot.Cluster.original_limit,
  `SpinGap.Pilot.Cluster.original_words,
  `SpinGap.Pilot.Cluster.original_mean,
  `SpinGap.Pilot.Cluster.original_sequence,
  `SpinGap.Pilot.Cluster.Compatible.invariant,
  `SpinGap.Pilot.Cluster.Compatible.identify_word,
  `SpinGap.Pilot.Cluster.Compatible.only_map,
  `SpinGap.Pilot.Cluster.Compatible.original_field,
  `SpinGap.Pilot.Cluster.Compatible.original_group,
  `SpinGap.Pilot.Cluster.Compatible.original_projection,
  `SpinGap.Pilot.Cluster.Compatible.original_generator,
  `SpinGap.Pilot.Cluster.Compatible.original_spin,
  `SpinGap.Pilot.Cluster.convolution_swap,
  `SpinGap.Pilot.Cluster.smooth_limit_test,
  `SpinGap.Pilot.Cluster.samples_countable,
  `SpinGap.Pilot.Cluster.samples_shape,
  `SpinGap.Pilot.Cluster.samples_determine,
  `SpinGap.Pilot.Cluster.Determines.words,
  `SpinGap.Pilot.Cluster.Determines.annihilates,
  `SpinGap.Pilot.Cluster.Determines.diagonal,
  `SpinGap.Pilot.Cluster.WordSystem.sampled_iff,
  `SpinGap.Pilot.Cluster.Determines.checks,
  `SpinGap.Pilot.Cluster.sampled_conditions,
  `SpinGap.Pilot.Cluster.Determines.energy,
  `SpinGap.Pilot.Cluster.sampled_limit,
  `SpinGap.Pilot.Cluster.sampled_gap,
  `SpinGap.Pilot.Cluster.sampled_edges]

def waves : List Name := [
  `SpinGap.Pilot.Cluster.direct,
  `SpinGap.Pilot.Cluster.reversed,
  `SpinGap.Pilot.Cluster.smooth_limit,
  `SpinGap.Pilot.Cluster.uniform,
  `SpinGap.Pilot.Cluster.positive_tests,
  `SpinGap.Pilot.Cluster.off_origin,
  `SpinGap.Pilot.Cluster.fixed_limit]

def spaceSteps : List Name := [
  `SpinGap.Pilot.Cluster.Escapes.separate,
  `SpinGap.Pilot.Cluster.swap_blocks,
  `SpinGap.Pilot.Cluster.WordSystem.exchange,
  `SpinGap.Pilot.Cluster.WordSystem.compact_limit,
  `SpinGap.Pilot.Cluster.vary_continuous,
  `SpinGap.Pilot.Cluster.span_extend,
  `SpinGap.Pilot.Cluster.WordSystem.limit,
  `SpinGap.Pilot.Last.Bochner.Regular.bochner]

def samplesSteps : List Name := [
  `SpinGap.Pilot.Cluster.convolution_swap,
  `SpinGap.Pilot.Cluster.smooth_limit_test,
  `SpinGap.Pilot.Cluster.samples_determine,
  `SpinGap.Pilot.Cluster.Determines.words,
  `SpinGap.Pilot.Cluster.Determines.annihilates,
  `SpinGap.Pilot.Cluster.Determines.diagonal,
  `SpinGap.Pilot.Cluster.WordSystem.sampled_iff,
  `SpinGap.Pilot.Cluster.Determines.checks,
  `SpinGap.Pilot.Cluster.sampled_conditions,
  `SpinGap.Pilot.Cluster.average_limit]

def excluded : List Name := [
  `SpinGap.Pilot.Wightman.FieldsOn.proposition_one_b,
  `SpinGap.Pilot.Wightman.FieldsOn.theorem_one,
  `SpinGap.Pilot.Wightman.FieldsOn.theorem_one_scalar,
  `SpinGap.Pilot.Wightman.FieldsOn.inequality_two_scalar,
  `SpinGap.Theory.operator_gap,
  `SpinGap.Theory.two_sided,
  `SpinGap.Pilot.Reconstruction.Functionals.operator_gap,
  `SpinGap.Pilot.Reconstruction.Functionals.operator_edges,
  `SpinGap.Pilot.Reconstruction.Functionals.theorem_one,
  `SpinGap.Pilot.Reconstruction.Functionals.inequality_two]

def verify (g : Checks) : IO Unit := do
  for n in goals do g.proof n
  for n in waves ++ spaceSteps ++ samplesSteps ++ excluded do
    g.known n
  g.path `SpinGap.Pilot.Cluster.WordSystem.limit
    (waves ++ spaceSteps)
    ([`SpinGap.Pilot.Cluster.vacuum_cut,`SpinGap.Pilot.Cluster.WordSystem.Simple,
      `SpinGap.Pilot.Last.Data,`SpinGap.Pilot.Last.VacuumTests] ++ excluded)
  g.path `SpinGap.Pilot.Cluster.original_limit
    (waves ++ spaceSteps ++ [`SpinGap.Pilot.Cluster.vacuum_cut]) excluded
  g.path `SpinGap.Pilot.Cluster.sampled_limit
    (waves ++ spaceSteps ++ samplesSteps) excluded
  for (n,k) in [(`SpinGap.Pilot.Cluster.Compatible.original_field,
                 `SpinGap.Pilot.Reconstruction.Cyclic.intertwines_field),
                (`SpinGap.Pilot.Cluster.Compatible.original_group,
                 `SpinGap.Pilot.Reconstruction.Cyclic.intertwines_motion),
                (`SpinGap.Pilot.Cluster.Compatible.original_projection,
                 `SpinGap.Pilot.Reconstruction.Cyclic.intertwines_projection),
                (`SpinGap.Pilot.Cluster.Compatible.original_generator,
                 `SpinGap.Pilot.Reconstruction.Cyclic.intertwines_generator),
                (`SpinGap.Pilot.Cluster.Compatible.original_spin,
                 `SpinGap.Pilot.Reconstruction.Functionals.spin_test)] do
    g.path n [k] excluded
  for (n,k) in [(`SpinGap.Pilot.Cluster.sampled_gap,
                 `SpinGap.Pilot.Reconstruction.Functionals.theorem_one),
                (`SpinGap.Pilot.Cluster.sampled_edges,
                 `SpinGap.Pilot.Reconstruction.Functionals.inequality_two)] do
    g.path n (waves ++ spaceSteps ++ samplesSteps ++
      [k,`SpinGap.Pilot.Wightman.FieldsOn.proposition_one_b]) []

end Cluster

namespace Reeh

def goals : List Name := [
  `SpinGap.Pilot.Reeh.Hol.maximum,
  `SpinGap.Pilot.Reeh.peak_inside,
  `SpinGap.Pilot.Reeh.peak_outside,
  `SpinGap.Pilot.Reeh.Approximable.unique,
  `SpinGap.Pilot.Reeh.laplace_hol,
  `SpinGap.Pilot.Reeh.reduce_small,
  `SpinGap.Pilot.Reeh.line_unique,
  `SpinGap.Pilot.Reeh.Spectrum.analytic,
  `SpinGap.Pilot.Reeh.local_growth,
  `SpinGap.Pilot.Reeh.moving_test,
  `SpinGap.Pilot.Reeh.word_growth,
  `SpinGap.Pilot.Reeh.cones_span,
  `SpinGap.Pilot.Reeh.Spectrum.propagates,
  `SpinGap.Pilot.Reeh.Spectrum.unique,
  `SpinGap.Pilot.Reeh.Spectrum.unrestricted,
  `SpinGap.Pilot.Reeh.Spectrum.separates,
  `SpinGap.Pilot.Reeh.Spectrum.reeh_schlieder,
  `SpinGap.Pilot.Reeh.local_determine,
  `SpinGap.Pilot.Reeh.countable_selected,
  `SpinGap.Pilot.Reeh.Spectrum.sampled_total,
  `SpinGap.Pilot.Reeh.Spectrum.excited,
  `SpinGap.Pilot.Reeh.common_exterior,
  `SpinGap.Pilot.Reeh.square_iff,
  `SpinGap.Pilot.Reeh.Spectrum.separating,
  `SpinGap.Pilot.Reeh.Spectrum.square_test,
  `SpinGap.Pilot.Reeh.verification,
  `SpinGap.Pilot.Reeh.term_summable,
  `SpinGap.Pilot.Reeh.series_apply,
  `SpinGap.Pilot.Reeh.response_convolution,
  `SpinGap.Pilot.Reeh.response_center,
  `SpinGap.Pilot.Reeh.piece_wave,
  `SpinGap.Pilot.Reeh.combined_response,
  `SpinGap.Pilot.Reeh.wave_test,
  `SpinGap.Pilot.Reeh.integrate_response,
  `SpinGap.Pilot.Reeh.WaveTest.detect,
  `SpinGap.Pilot.Reeh.one_local,
  `SpinGap.Pilot.Reeh.one_global,
  `SpinGap.Pilot.Reeh.field_equation,
  `SpinGap.Pilot.Reeh.symmetry_iff,
  `SpinGap.Pilot.Reeh.divergence_iff,
  `SpinGap.Pilot.Reeh.charge_test,
  `SpinGap.Pilot.Reeh.Window.exists_window,
  `SpinGap.Pilot.Reeh.slides,
  `SpinGap.Pilot.Reeh.fixed_action,
  `SpinGap.Pilot.Reeh.charge_iff,
  `SpinGap.Pilot.Reeh.operator_charge_iff,
  `SpinGap.Pilot.Reeh.residual_nonneg,
  `SpinGap.Pilot.Reeh.residual_zero,
  `SpinGap.Pilot.Reeh.test_pair,
  `SpinGap.Pilot.Reeh.Current.charges,
  `SpinGap.Pilot.Reeh.Current.exact_criterion,
  `SpinGap.Pilot.Reeh.Current.independent,
  `SpinGap.Pilot.Reeh.Current.ward,
  `SpinGap.Pilot.Reeh.simple_iff,
  `SpinGap.Pilot.Reeh.patch_absent,
  `SpinGap.Pilot.Reeh.patch_energy,
  `SpinGap.Pilot.Reeh.base_iff,
  `SpinGap.Pilot.Reeh.Current.gap,
  `SpinGap.Pilot.Reeh.Current.operator_gap,
  `SpinGap.Pilot.Reeh.Current.edges,
  `SpinGap.Pilot.Reeh.original_cyclic,
  `SpinGap.Pilot.Reeh.original_total,
  `SpinGap.Pilot.Reeh.original_charge,
  `SpinGap.Pilot.Reeh.original_residual,
  `SpinGap.Pilot.Reeh.Base.gap,
  `SpinGap.Pilot.Reeh.Base.edges]

def continuation : List Name := [
  `SpinGap.Pilot.Reeh.Hol.maximum,
  `SpinGap.Pilot.Reeh.peak_inside,
  `SpinGap.Pilot.Reeh.peak_outside,
  `SpinGap.Pilot.Reeh.Approximable.unique,
  `SpinGap.Pilot.Reeh.laplace_hol,
  `SpinGap.Pilot.Reeh.line_unique,
  `SpinGap.Pilot.Reeh.Spectrum.analytic,
  `SpinGap.Pilot.Reeh.local_growth,
  `SpinGap.Pilot.Reeh.moving_test,
  `SpinGap.Pilot.Reeh.word_growth,
  `SpinGap.Pilot.Reeh.cones_span,
  `SpinGap.Pilot.Reeh.Spectrum.unique,
  `SpinGap.Pilot.Reeh.Spectrum.unrestricted,
  `SpinGap.Pilot.Reeh.Spectrum.separates,
  `SpinGap.Pilot.Last.Bochner.Regular.bochner]

def localitySteps : List Name := [
  `SpinGap.Pilot.Reeh.common_exterior,
  `SpinGap.Pilot.Reeh.Spectrum.separating,
  `SpinGap.Pilot.Reeh.Spectrum.square_test]

def waveSteps : List Name := [
  `SpinGap.Pilot.Reeh.term_summable,
  `SpinGap.Pilot.Reeh.series_apply,
  `SpinGap.Pilot.Reeh.response_convolution,
  `SpinGap.Pilot.Reeh.response_center,
  `SpinGap.Pilot.Reeh.piece_wave,
  `SpinGap.Pilot.Reeh.combined_response,
  `SpinGap.Pilot.Reeh.wave_test,
  `SpinGap.Pilot.Reeh.integrate_response,
  `SpinGap.Pilot.Reeh.WaveTest.detect,
  `SpinGap.Pilot.Reeh.one_local]

def chargeSteps : List Name := [
  `SpinGap.Pilot.Reeh.charge_test,
  `SpinGap.Pilot.Reeh.slides,
  `SpinGap.Pilot.Wightman.FieldsOn.CompactStress.time_independent,
  `SpinGap.Pilot.Wightman.FieldsOn.CompactStress.space_independent,
  `SpinGap.Pilot.Wightman.FieldsOn.prescribed_vacuum_iff,
  `SpinGap.Pilot.Reeh.charge_iff]

def checks : List Name := [
  `SpinGap.Pilot.Reeh.residual_zero,
  `SpinGap.Pilot.Reeh.symmetry_iff,
  `SpinGap.Pilot.Reeh.divergence_iff,
  `SpinGap.Pilot.Reeh.field_equation]

def excluded : List Name := [
  `SpinGap.Pilot.Wightman.FieldsOn.proposition_one_b,
  `SpinGap.Pilot.Wightman.FieldsOn.theorem_one,
  `SpinGap.Pilot.Wightman.FieldsOn.theorem_one_scalar,
  `SpinGap.Pilot.Wightman.FieldsOn.inequality_two_scalar,
  `SpinGap.Theory.operator_gap,
  `SpinGap.Theory.two_sided,
  `SpinGap.Pilot.Reconstruction.Functionals.operator_gap,
  `SpinGap.Pilot.Reconstruction.Functionals.operator_edges,
  `SpinGap.Pilot.Reconstruction.Functionals.theorem_one,
  `SpinGap.Pilot.Reconstruction.Functionals.inequality_two]

def verify (g : Checks) : IO Unit := do
  for n in goals do g.proof n
  for n in continuation ++ localitySteps ++ waveSteps ++ chargeSteps ++ checks ++ excluded do
    g.known n
  g.path `SpinGap.Pilot.Reeh.Spectrum.reeh_schlieder continuation
    ([`SpinGap.Pilot.Reconstruction.Functionals.Local,`SpinGap.Pilot.Last.Data,
      `SpinGap.Pilot.Cluster.WordSystem.Simple,`SpinGap.Pilot.Reconstruction.Conditions] ++ excluded)
  g.path `SpinGap.Pilot.Reeh.verification (continuation ++ localitySteps)
    ([`SpinGap.Pilot.Last.Data,`SpinGap.Pilot.Cluster.WordSystem.Simple,
      `SpinGap.Pilot.Reconstruction.Conditions] ++ excluded)
  g.path `SpinGap.Pilot.Reeh.original_charge
    (continuation ++ localitySteps ++ waveSteps ++ chargeSteps) excluded
  let steps := continuation ++ localitySteps ++ waveSteps ++ chargeSteps ++ checks
  g.path `SpinGap.Pilot.Reeh.Current.exact_criterion steps excluded
  let ward := `SpinGap.Pilot.Wightman.FieldsOn.proposition_one_b
  g.path `SpinGap.Pilot.Reeh.Current.ward (ward :: steps) (excluded.erase ward)
  for (n,k) in [(`SpinGap.Pilot.Reeh.Current.gap,
                 `SpinGap.Pilot.Reconstruction.Functionals.theorem_one),
                (`SpinGap.Pilot.Reeh.Current.operator_gap,
                 `SpinGap.Pilot.Reconstruction.Functionals.operator_gap),
                (`SpinGap.Pilot.Reeh.Current.edges,
                 `SpinGap.Pilot.Reconstruction.Functionals.inequality_two)] do
    g.path n (k :: ward :: steps) []
  for n in [`SpinGap.Pilot.Reeh.Base.gap,`SpinGap.Pilot.Reeh.Base.edges] do
    g.path n ([`SpinGap.Pilot.Reeh.base_iff,`SpinGap.Pilot.Reeh.Spectrum.sampled_total,
       `SpinGap.Pilot.Reeh.simple_iff,ward] ++ steps) []

end Reeh

namespace Criterion

def goals : List Name := [
  `SpinGap.Pilot.Criterion.smooth_window,
  `SpinGap.Pilot.Criterion.exists_mask,
  `SpinGap.Pilot.Criterion.Mask.open_set,
  `SpinGap.Pilot.Criterion.Mask.measure_zero,
  `SpinGap.Pilot.Criterion.Mask.detects,
  `SpinGap.Pilot.Criterion.Mask.independent,
  `SpinGap.Pilot.Criterion.word_zero,
  `SpinGap.Pilot.Criterion.entry_eq,
  `SpinGap.Pilot.Criterion.as_pair,
  `SpinGap.Pilot.Criterion.spin_integral,
  `SpinGap.Pilot.Criterion.spin_real,
  `SpinGap.Pilot.Criterion.spin_nonneg,
  `SpinGap.Pilot.Criterion.spin_zero,
  `SpinGap.Pilot.Criterion.spin_positive,
  `SpinGap.Pilot.Criterion.threshold,
  `SpinGap.Pilot.Criterion.threshold_complex,
  `SpinGap.Pilot.Criterion.probes_at,
  `SpinGap.Pilot.Criterion.Probes.nonnegative,
  `SpinGap.Pilot.Criterion.Probes.criterion,
  `SpinGap.Pilot.Criterion.Probes.independent,
  `SpinGap.Pilot.Criterion.count,
  `SpinGap.Pilot.Criterion.size,
  `SpinGap.Pilot.Criterion.evaluate_eq,
  `SpinGap.Pilot.Criterion.finite_criterion,
  `SpinGap.Pilot.Criterion.same_value,
  `SpinGap.Pilot.Criterion.current_iff,
  `SpinGap.Pilot.Criterion.original_iff,
  `SpinGap.Pilot.Criterion.theorem_one,
  `SpinGap.Pilot.Criterion.operator_gap,
  `SpinGap.Pilot.Criterion.ward,
  `SpinGap.Pilot.Criterion.inputs_iff,
  `SpinGap.Pilot.Criterion.local_zero,
  `SpinGap.Pilot.Criterion.energy_eq,
  `SpinGap.Pilot.Criterion.inequality_two,
  `SpinGap.Pilot.Criterion.edge_sets,
  `SpinGap.Pilot.Criterion.error_bound,
  `SpinGap.Pilot.Criterion.continuous_evaluate,
  `SpinGap.Pilot.Criterion.rejects,
  `SpinGap.Pilot.Criterion.limit_eq,
  `SpinGap.Pilot.Criterion.limit_criterion,
  `SpinGap.Pilot.Criterion.limit_gap,
  `SpinGap.Pilot.Criterion.limit_operator,
  `SpinGap.Pilot.Criterion.Inputs.gap,
  `SpinGap.Pilot.Criterion.Inputs.edges]

def maskSteps : List Name := [
  `SpinGap.Pilot.Reeh.integrate_response,
  `SpinGap.Pilot.Criterion.Mask.measure_zero,
  `SpinGap.Pilot.Criterion.Mask.detects,
  `SpinGap.Pilot.Last.Bochner.Regular.bochner,
  `SpinGap.Pilot.Last.Bochner.Regular.spectral_zero_iff]

def probeSteps : List Name := [
  `SpinGap.Pilot.Criterion.entry_eq,
  `SpinGap.Pilot.Cluster.convolution_apply,
  `SpinGap.Pilot.Criterion.spin_integral,
  `SpinGap.Pilot.Criterion.as_pair,
  `SpinGap.Pilot.Criterion.spin_zero,
  `SpinGap.Pilot.Criterion.threshold]

def tableSteps : List Name := [
  `SpinGap.Pilot.Criterion.evaluate_eq,
  `SpinGap.Pilot.Criterion.Probes.zero,
  `SpinGap.Pilot.Reeh.charge_iff,
  `SpinGap.Pilot.Reeh.Spectrum.separating,
  `SpinGap.Pilot.Reeh.slides,
  `SpinGap.Pilot.Reeh.field_equation]

def excluded : List Name := [
  `SpinGap.Pilot.Wightman.FieldsOn.proposition_one_b,
  `SpinGap.Pilot.Wightman.FieldsOn.theorem_one,
  `SpinGap.Pilot.Wightman.FieldsOn.theorem_one_scalar,
  `SpinGap.Pilot.Wightman.FieldsOn.inequality_two_scalar,
  `SpinGap.Theory.operator_gap,
  `SpinGap.Theory.two_sided,
  `SpinGap.Pilot.Reconstruction.Functionals.operator_gap,
  `SpinGap.Pilot.Reconstruction.Functionals.operator_edges,
  `SpinGap.Pilot.Reconstruction.Functionals.theorem_one,
  `SpinGap.Pilot.Reconstruction.Functionals.inequality_two]

def verify (g : Checks) : IO Unit := do
  for n in goals do g.proof n
  for n in maskSteps ++ probeSteps ++ tableSteps ++ excluded do
    g.known n
  g.path `SpinGap.Pilot.Criterion.probes_at
    [`SpinGap.Pilot.Reeh.test_pair,`SpinGap.Pilot.Criterion.exists_mask,
     `SpinGap.Pilot.Criterion.smooth_window,`SpinGap.Pilot.Reeh.term_summable]
    ([`SpinGap.Pilot.Reconstruction.Functionals,`SpinGap.Pilot.Reconstruction.Conditions] ++ excluded)
  g.path `SpinGap.Pilot.Criterion.threshold (maskSteps ++ probeSteps)
    ([`SpinGap.Pilot.Reconstruction.Functionals.Local,`SpinGap.Pilot.Reconstruction.Conditions,
      `SpinGap.Pilot.Reconstruction.TensorData,`SpinGap.Pilot.Reeh.charge_iff] ++ excluded)
  let steps := maskSteps ++ probeSteps ++ tableSteps
  g.path `SpinGap.Pilot.Criterion.finite_criterion
    (`SpinGap.Pilot.Reeh.Current.exact_criterion :: steps) excluded
  g.path `SpinGap.Pilot.Criterion.original_iff
    (`SpinGap.Pilot.Reeh.original_residual :: `SpinGap.Pilot.Cluster.Compatible.original_spin ::
      maskSteps ++ probeSteps) excluded
  g.path `SpinGap.Pilot.Criterion.error_bound
    [`SpinGap.Pilot.Criterion.square_bound,`SpinGap.Pilot.Criterion.probe_bound]
    ([`SpinGap.Pilot.Reconstruction.Functionals] ++ excluded)
  let ward := `SpinGap.Pilot.Wightman.FieldsOn.proposition_one_b
  g.path `SpinGap.Pilot.Criterion.ward (ward :: steps) (excluded.erase ward)
  for (n,k) in [(`SpinGap.Pilot.Criterion.theorem_one,`SpinGap.Pilot.Reeh.Current.gap),
                (`SpinGap.Pilot.Criterion.operator_gap,`SpinGap.Pilot.Reeh.Current.operator_gap),
                (`SpinGap.Pilot.Criterion.edge_sets,`SpinGap.Pilot.Reeh.Current.edges)] do
    g.path n (k :: ward :: steps) []
  for n in [`SpinGap.Pilot.Criterion.limit_gap,`SpinGap.Pilot.Criterion.limit_operator] do
    g.path n ([`SpinGap.Pilot.Criterion.continuous_evaluate,
      `SpinGap.Pilot.Criterion.limit_eq,ward] ++ steps) []
  for n in [`SpinGap.Pilot.Criterion.Inputs.gap,`SpinGap.Pilot.Criterion.Inputs.edges] do
    g.path n ([`SpinGap.Pilot.Criterion.inputs_iff,`SpinGap.Pilot.Criterion.word_zero,
      `SpinGap.Pilot.Criterion.exists_mask,`SpinGap.Pilot.Reeh.base_iff,ward] ++ steps) []

end Criterion

namespace Limits

def goals : List Name := [
  `SpinGap.Pilot.Limits.bounded,
  `SpinGap.Pilot.Limits.uniform_at_zero,
  `SpinGap.Pilot.Limits.continuous_limit,
  `SpinGap.Pilot.Limits.Approaches.insertion,
  `SpinGap.Pilot.Limits.form_limit,
  `SpinGap.Pilot.Limits.positive_limit,
  `SpinGap.Pilot.Limits.Approaches.positive,
  `SpinGap.Pilot.Limits.Approaches.coefficient,
  `SpinGap.Pilot.Limits.Approaches.covariant_of,
  `SpinGap.Pilot.Limits.Approaches.local_of,
  `SpinGap.Pilot.Limits.stationary_bound,
  `SpinGap.Pilot.Limits.Approaches.uniform,
  `SpinGap.Pilot.Limits.integral_limit,
  `SpinGap.Pilot.Limits.spectral_limit,
  `SpinGap.Pilot.Limits.Approaches.diagonal_zero,
  `SpinGap.Pilot.Limits.Approaches.connected_limit,
  `SpinGap.Pilot.Limits.Approaches.connected_zero,
  `SpinGap.Pilot.Limits.connected_pair,
  `SpinGap.Pilot.Limits.vacuum_projection,
  `SpinGap.Pilot.Limits.connected_simple,
  `SpinGap.Pilot.Limits.singleton_zero,
  `SpinGap.Pilot.Limits.subtract,
  `SpinGap.Pilot.Limits.remove_vacuum,
  `SpinGap.Pilot.Limits.patch_connected,
  `SpinGap.Pilot.Limits.restore,
  `SpinGap.Pilot.Limits.connected_iff,
  `SpinGap.Pilot.Limits.quiet_iff,
  `SpinGap.Pilot.Limits.two_tests,
  `SpinGap.Pilot.Limits.atom_bound,
  `SpinGap.Pilot.Limits.limit_average,
  `SpinGap.Pilot.Limits.Approaches.avg_limit,
  `SpinGap.Pilot.Limits.atom_iff,
  `SpinGap.Pilot.Limits.no_atom_test,
  `SpinGap.Pilot.Limits.no_atom_simple,
  `SpinGap.Pilot.Limits.Approaches.simple_iff,
  `SpinGap.Pilot.Limits.Approaches.forward_iff,
  `SpinGap.Pilot.Limits.Approaches.tests_iff,
  `SpinGap.Pilot.Limits.Approaches.scores,
  `SpinGap.Pilot.Limits.Approaches.scores_iff,
  `SpinGap.Pilot.Limits.Approaches.scheme_iff,
  `SpinGap.Pilot.Limits.Scheme.conditions,
  `SpinGap.Pilot.Limits.Scheme.threshold,
  `SpinGap.Pilot.Limits.Scheme.normalization,
  `SpinGap.Pilot.Limits.Scheme.cluster,
  `SpinGap.Pilot.Limits.Scheme.gap,
  `SpinGap.Pilot.Limits.Scheme.ward,
  `SpinGap.Pilot.Limits.Scheme.operator_gap,
  `SpinGap.Pilot.Limits.Scheme.edges,
  `SpinGap.Pilot.Limits.spectral_frequent,
  `SpinGap.Pilot.Limits.Approaches.basic,
  `SpinGap.Pilot.Limits.Approaches.isolated,
  `SpinGap.Pilot.Limits.endpoint,
  `SpinGap.Pilot.Limits.certified_iff,
  `SpinGap.Pilot.Limits.Certified.gap,
  `SpinGap.Pilot.Limits.Approaches.frequent_conditions,
  `SpinGap.Pilot.Limits.Approaches.frequent,
  `SpinGap.Pilot.Limits.Approaches.transfer,
  `SpinGap.Pilot.Limits.Approaches.variable_threshold,
  `SpinGap.Pilot.Limits.edges_of,
  `SpinGap.Pilot.Limits.Approaches.energy_upper,
  `SpinGap.Pilot.Limits.Approaches.spin_upper,
  `SpinGap.Pilot.Limits.Approaches.semicontinuity,
  `SpinGap.Pilot.Limits.Approaches.positive_limsup,
  `SpinGap.Pilot.Limits.Approaches.inherited_edges,
  `SpinGap.Pilot.Limits.Approaches.unbounded,
  `SpinGap.Pilot.Limits.no_variance,
  `SpinGap.Pilot.Limits.Approaches.limsup_gap,
  `SpinGap.Pilot.Limits.Approaches.limsup_operator,
  `SpinGap.Pilot.Limits.Approaches.factorizes,
  `SpinGap.Pilot.Limits.Approaches.bounded_above]

def rebuild : List Name := [
  `SpinGap.Pilot.Limits.continuous_limit,
  `SpinGap.Pilot.Limits.bounded,
  `SpinGap.Pilot.Limits.uniform_at_zero,
  `SpinGap.Pilot.Limits.Approaches.slots,
  `SpinGap.Pilot.Limits.Approaches.positive,
  `SpinGap.Pilot.Limits.positive_limit,
  `SpinGap.Pilot.Limits.form_limit,
  `SpinGap.Pilot.Limits.Approaches.limit]

def testSteps : List Name := [
  `SpinGap.Pilot.Limits.Approaches.covariant_of,
  `SpinGap.Pilot.Limits.Approaches.local_of,
  `SpinGap.Pilot.Limits.Approaches.uniform,
  `SpinGap.Pilot.Limits.integral_limit,
  `SpinGap.Pilot.Limits.Approaches.diagonal_read,
  `SpinGap.Pilot.Limits.Approaches.forward_iff,
  `SpinGap.Pilot.Limits.atom_bound,
  `SpinGap.Pilot.Limits.limit_average,
  `SpinGap.Pilot.Limits.atom_iff,
  `SpinGap.Pilot.Limits.Approaches.avg_limit,
  `SpinGap.Pilot.Limits.no_atom_simple,
  `SpinGap.Pilot.Reeh.simple_iff,
  `SpinGap.Pilot.Limits.Approaches.tests_iff]

def transferSteps : List Name := [
  `SpinGap.Pilot.Limits.Approaches.basic,
  `SpinGap.Pilot.Limits.spectral_frequent,
  `SpinGap.Pilot.Limits.Approaches.connected_often,
  `SpinGap.Pilot.Limits.connected_simple,
  `SpinGap.Pilot.Limits.connected_iff,
  `SpinGap.Pilot.Limits.subtract,
  `SpinGap.Pilot.Limits.Approaches.isolated,
  `SpinGap.Pilot.Limits.Certified.gap,
  `SpinGap.Pilot.Limits.Approaches.frequent_conditions,
  `SpinGap.Pilot.Limits.Approaches.scores,
  `SpinGap.Pilot.Criterion.finite_criterion,
  `SpinGap.Pilot.Limits.Approaches.frequent,
  `SpinGap.Pilot.Wightman.FieldsOn.proposition_one_b]

def excluded : List Name := [
  `SpinGap.Pilot.Wightman.FieldsOn.proposition_one_b,
  `SpinGap.Pilot.Wightman.FieldsOn.theorem_one,
  `SpinGap.Pilot.Wightman.FieldsOn.theorem_one_scalar,
  `SpinGap.Pilot.Wightman.FieldsOn.inequality_two_scalar,
  `SpinGap.Theory.operator_gap,
  `SpinGap.Theory.two_sided,
  `SpinGap.Pilot.Reconstruction.Functionals.operator_gap,
  `SpinGap.Pilot.Reconstruction.Functionals.operator_edges,
  `SpinGap.Pilot.Reconstruction.Functionals.theorem_one,
  `SpinGap.Pilot.Reconstruction.Functionals.inequality_two]

def verify (g : Checks) : IO Unit := do
  for n in goals do g.proof n
  for n in rebuild ++ testSteps ++ transferSteps ++ excluded do
    g.known n
  g.path `SpinGap.Pilot.Limits.Approaches.limit rebuild
    ([`SpinGap.Pilot.Reconstruction.Functionals.Local,`SpinGap.Pilot.Reconstruction.Conditions,
      `SpinGap.Pilot.Limits.Stationary] ++ excluded)
  g.path `SpinGap.Pilot.Limits.Approaches.tests_iff (rebuild ++ testSteps)
    ([`SpinGap.Pilot.Limits.Certified,`SpinGap.Pilot.Limits.Approaches.isolated] ++ excluded)
  g.path `SpinGap.Pilot.Limits.Approaches.scheme_iff
    ([`SpinGap.Pilot.Limits.Approaches.scores,`SpinGap.Pilot.Criterion.finite_criterion,
      `SpinGap.Pilot.Reeh.Current.exact_criterion] ++ rebuild ++ testSteps) excluded
  g.path `SpinGap.Pilot.Limits.Scheme.cluster (rebuild ++ testSteps)
    (`SpinGap.Pilot.Limits.Approaches.transfer :: excluded)
  for (n,k) in [(`SpinGap.Pilot.Limits.Scheme.gap,`SpinGap.Pilot.Criterion.theorem_one),
                (`SpinGap.Pilot.Limits.Scheme.operator_gap,`SpinGap.Pilot.Criterion.operator_gap),
                (`SpinGap.Pilot.Limits.Scheme.edges,`SpinGap.Pilot.Criterion.edge_sets)] do
    g.path n ([k,`SpinGap.Pilot.Limits.Approaches.scores,
      `SpinGap.Pilot.Wightman.FieldsOn.proposition_one_b] ++ rebuild ++ testSteps)
      [`SpinGap.Pilot.Limits.Approaches.transfer,`SpinGap.Pilot.Limits.Approaches.frequent_conditions]
  g.path `SpinGap.Pilot.Limits.Approaches.isolated
    ([`SpinGap.Pilot.Limits.subtract,`SpinGap.Pilot.Limits.connected_iff,
      `SpinGap.Pilot.Limits.Approaches.connected_often] ++ rebuild) excluded
  let steps := rebuild ++ transferSteps
  for n in [`SpinGap.Pilot.Limits.Approaches.limsup_gap,
            `SpinGap.Pilot.Limits.Approaches.limsup_operator] do
    g.path n ([`SpinGap.Pilot.Limits.endpoint,`SpinGap.Pilot.Limits.Approaches.transfer,
      `SpinGap.Pilot.Limits.Approaches.positive_limsup] ++ steps)
      [`SpinGap.Pilot.Limits.NoAtom,`SpinGap.Pilot.Limits.Tests]
  g.path `SpinGap.Pilot.Limits.Approaches.inherited_edges
    ([`SpinGap.Pilot.Limits.Approaches.semicontinuity,
      `SpinGap.Pilot.Limits.Approaches.energy_upper,`SpinGap.Pilot.Limits.edges_of] ++ steps) []
  g.path `SpinGap.Pilot.Limits.Approaches.factorizes
    ([`SpinGap.Pilot.Limits.Approaches.unbounded,`SpinGap.Pilot.Limits.no_variance,
      `SpinGap.Pilot.Limits.Approaches.spin_upper] ++ steps) []

end Limits

namespace Shell

def goals : List Name := [
  `SpinGap.Pilot.Shell.square_point,
  `SpinGap.Pilot.Shell.square_two,
  `SpinGap.Pilot.Shell.lower_point,
  `SpinGap.Pilot.Shell.lower_two,
  `SpinGap.Pilot.Shell.pair_floor,
  `SpinGap.Pilot.Shell.energy_cut,
  `SpinGap.Pilot.Shell.pair_cut,
  `SpinGap.Pilot.Shell.Particle.cut,
  `SpinGap.Pilot.Shell.Particle.variance,
  `SpinGap.Pilot.Shell.Particle.exact_edges,
  `SpinGap.Pilot.Shell.Pairs.threshold,
  `SpinGap.Pilot.Shell.response_smear,
  `SpinGap.Pilot.Shell.response_partial,
  `SpinGap.Pilot.Shell.response_pulse,
  `SpinGap.Pilot.Shell.response_adj,
  `SpinGap.Pilot.Shell.shell_bound,
  `SpinGap.Pilot.Shell.shell_open,
  `SpinGap.Pilot.Shell.prod_growth,
  `SpinGap.Pilot.Shell.Rapid.integrable,
  `SpinGap.Pilot.Shell.Rapid.pull,
  `SpinGap.Pilot.Shell.Rapid.times,
  `SpinGap.Pilot.Shell.Rapid.tensor,
  `SpinGap.Pilot.Shell.norm_energy,
  `SpinGap.Pilot.Shell.energy_upper,
  `SpinGap.Pilot.Shell.point_rapid,
  `SpinGap.Pilot.Shell.two_rapid,
  `SpinGap.Pilot.Shell.vertex_growth,
  `SpinGap.Pilot.Shell.Rapid.finite,
  `SpinGap.Pilot.Shell.weighted_char,
  `SpinGap.Pilot.Shell.mode_rapid,
  `SpinGap.Pilot.Shell.ScalarForm.particle,
  `SpinGap.Pilot.Shell.ScalarForm.heat,
  `SpinGap.Pilot.Shell.ScalarForm.local_test,
  `SpinGap.Pilot.Shell.amplitude_eq,
  `SpinGap.Pilot.Shell.TensorForm.probe_law,
  `SpinGap.Pilot.Shell.TensorForm.pairs,
  `SpinGap.Pilot.Shell.active_at,
  `SpinGap.Pilot.Shell.weighted_open,
  `SpinGap.Pilot.Shell.mass_continuum,
  `SpinGap.Pilot.Shell.energy_continuum,
  `SpinGap.Pilot.Shell.TensorForm.continuum,
  `SpinGap.Pilot.Shell.TensorForm.threshold,
  `SpinGap.Pilot.Shell.null_combination,
  `SpinGap.Pilot.Shell.TensorForm.symmetric,
  `SpinGap.Pilot.Shell.mode_conserved,
  `SpinGap.Pilot.Shell.TensorForm.conserved,
  `SpinGap.Pilot.Shell.all_slots,
  `SpinGap.Pilot.Shell.TensorForm.symmetric_words,
  `SpinGap.Pilot.Shell.TensorForm.conserved_words,
  `SpinGap.Pilot.Shell.kg_scalar,
  `SpinGap.Pilot.Shell.ScalarForm.kg_norm,
  `SpinGap.Pilot.Shell.ScalarForm.klein_gordon,
  `SpinGap.Pilot.Shell.ScalarForm.diagonal,
  `SpinGap.Pilot.Shell.TensorForm.diagonal,
  `SpinGap.Pilot.Shell.TensorForm.probe_diagonal,
  `SpinGap.Pilot.Shell.TensorForm.probe_mass,
  `SpinGap.Pilot.Shell.fixed_projection,
  `SpinGap.Pilot.Shell.ScalarForm.on_surface,
  `SpinGap.Pilot.Shell.TensorForm.off_surface,
  `SpinGap.Pilot.Shell.mixed_zero,
  `SpinGap.Pilot.Shell.ScalarForm.centered,
  `SpinGap.Pilot.Shell.TensorForm.centered,
  `SpinGap.Pilot.Shell.ScalarForm.no_rest_atom,
  `SpinGap.Pilot.Shell.operator_saturation,
  `SpinGap.Pilot.Shell.upper_constant,
  `SpinGap.Pilot.Shell.best_constant,
  `SpinGap.Pilot.Shell.normalization_iff,
  `SpinGap.Pilot.Shell.table_iff,
  `SpinGap.Pilot.Shell.saturation,
  `SpinGap.Pilot.Shell.exact_spectrum]

def pairSteps : List Name := [
  `SpinGap.Pilot.Shell.active_at,
  `SpinGap.Pilot.Shell.opposite,
  `SpinGap.Pilot.Shell.amplitude_eq,
  `SpinGap.FreeScalar.vertex_signal,
  `SpinGap.FreeScalar.pair_values,
  `SpinGap.Pilot.Shell.response_pulse,
  `SpinGap.Pilot.Shell.response_smear,
  `SpinGap.Pilot.Shell.weighted_open,
  `SpinGap.FreeScalar.invariant_floor]

def lawSteps : List Name := [
  `SpinGap.Pilot.Shell.TensorForm.probe_law,
  `SpinGap.Pilot.Shell.gram_sub,
  `SpinGap.Pilot.Shell.mode_rapid,
  `SpinGap.Pilot.Shell.vertex_growth,
  `SpinGap.Pilot.Shell.two_rapid,
  `SpinGap.Pilot.Shell.weighted_char,
  `SpinGap.Pilot.Shell.Rapid.cross,
  `SpinGap.Pilot.Shell.Rapid.integrable,
  `SpinGap.Pilot.Shell.Rapid.finite]

def slotSteps : List Name := [
  `SpinGap.Pilot.Shell.all_slots,
  `SpinGap.Pilot.Shell.null_combination,
  `SpinGap.Pilot.Shell.vanish_column,
  `SpinGap.Pilot.Shell.Rapid.integrable,
  `SpinGap.Pilot.Reeh.Spectrum.square_test,
  `SpinGap.Pilot.Reeh.Spectrum.separating,
  `SpinGap.Pilot.Cluster.samples_determine]

def sharpSteps : List Name := [
  `SpinGap.Pilot.Shell.Particle.pin,
  `SpinGap.Pilot.Shell.Particle.variance,
  `SpinGap.Pilot.Shell.Particle.cut,
  `SpinGap.Pilot.Shell.energy_cut,
  `SpinGap.Pilot.Shell.Pairs.threshold,
  `SpinGap.Pilot.Shell.pair_cut,
  `SpinGap.Pilot.Shell.pair_floor,
  `SpinGap.FreeScalar.invariant_floor,
  `SpinGap.Pilot.Wightman.FieldsOn.proposition_one_b]

def excluded : List Name := [
  `SpinGap.Pilot.Wightman.FieldsOn.proposition_one_b,
  `SpinGap.Pilot.Wightman.FieldsOn.theorem_one,
  `SpinGap.Pilot.Wightman.FieldsOn.theorem_one_scalar,
  `SpinGap.Pilot.Wightman.FieldsOn.inequality_two_scalar,
  `SpinGap.Theory.operator_gap,
  `SpinGap.Theory.two_sided,
  `SpinGap.Pilot.Reconstruction.Functionals.operator_gap,
  `SpinGap.Pilot.Reconstruction.Functionals.operator_edges,
  `SpinGap.Pilot.Reconstruction.Functionals.theorem_one,
  `SpinGap.Pilot.Reconstruction.Functionals.inequality_two]

def verify (g : Checks) : IO Unit := do
  for n in goals do g.proof n
  for n in lawSteps ++ pairSteps ++ slotSteps ++ sharpSteps ++ excluded do
    g.known n
  for n in [`SpinGap.Pilot.Shell.mass_continuum,`SpinGap.Pilot.Shell.energy_continuum] do
    g.path n pairSteps
      ([`SpinGap.Pilot.Reconstruction.Functionals,`SpinGap.Pilot.Shell.TensorForm] ++ excluded)
  for n in [`SpinGap.Pilot.Shell.TensorForm.continuum,
            `SpinGap.Pilot.Shell.TensorForm.threshold] do
    g.path n (lawSteps ++ pairSteps)
      ([`SpinGap.Pilot.Reconstruction.Conditions,`SpinGap.Pilot.Shell.ScalarForm] ++ excluded)
  g.path `SpinGap.Pilot.Shell.mixed_zero
    [`SpinGap.Pilot.Shell.TensorForm.off_surface,`SpinGap.Pilot.Shell.ScalarForm.on_surface,
     `SpinGap.Pilot.Shell.TensorForm.diagonal,`SpinGap.Pilot.Shell.ScalarForm.diagonal]
    excluded
  g.path `SpinGap.Pilot.Shell.ScalarForm.klein_gordon
    ([`SpinGap.Pilot.Shell.kg_scalar,`SpinGap.Pilot.Shell.response_partial] ++ slotSteps)
    (`SpinGap.Pilot.Reconstruction.Conditions :: excluded)
  g.path `SpinGap.Pilot.Shell.TensorForm.symmetric_words slotSteps excluded
  g.path `SpinGap.Pilot.Shell.TensorForm.conserved_words
    ([`SpinGap.Pilot.Shell.mode_conserved,`SpinGap.FreeScalar.vertex_conserved] ++ slotSteps)
    (`SpinGap.Pilot.Reconstruction.Conditions :: excluded)
  g.path `SpinGap.Pilot.Shell.table_iff
    ([`SpinGap.Pilot.Criterion.finite_criterion,`SpinGap.Pilot.Shell.TensorForm.threshold,
      `SpinGap.Pilot.Shell.normalization_iff] ++ lawSteps ++ pairSteps) excluded
  g.path `SpinGap.Pilot.Shell.saturation
    ([`SpinGap.Pilot.Shell.best_constant,`SpinGap.Pilot.Shell.ScalarForm.local_test,
      `SpinGap.Pilot.Shell.TensorForm.continuum,`SpinGap.Pilot.Shell.normalization_iff] ++
      sharpSteps ++ lawSteps ++ pairSteps) []
  g.path `SpinGap.Pilot.Shell.exact_spectrum
    ([`SpinGap.Pilot.Shell.operator_saturation,`SpinGap.Pilot.Shell.TensorForm.probe_mass,
      `SpinGap.Pilot.Reeh.charge_iff,`SpinGap.Pilot.Shell.ScalarForm.local_test,
      `SpinGap.Pilot.Shell.TensorForm.stress] ++ sharpSteps ++ lawSteps ++ slotSteps) []

end Shell

namespace Fock

def goals : List Name := [
  `SpinGap.Pilot.Fock.split_bound,
  `SpinGap.Pilot.Fock.majorant,
  `SpinGap.Pilot.Fock.integrate,
  `SpinGap.Pilot.Fock.move_front,
  `SpinGap.Pilot.Fock.emit_symmetric,
  `SpinGap.Pilot.Fock.emit_tuple,
  `SpinGap.Pilot.Fock.good_vacuum,
  `SpinGap.Pilot.Fock.Fast.emit,
  `SpinGap.Pilot.Fock.split_measure,
  `SpinGap.Pilot.Fock.integral_extract,
  `SpinGap.Pilot.Fock.average_step,
  `SpinGap.Pilot.Fock.average_emit,
  `SpinGap.Pilot.Fock.overlap_emit,
  `SpinGap.Pilot.Fock.bracket_nonnegative,
  `SpinGap.Pilot.Fock.bracket_vacuum,
  `SpinGap.Pilot.Fock.overlap_absorb,
  `SpinGap.Pilot.Fock.part_emit,
  `SpinGap.Pilot.Fock.Good.create,
  `SpinGap.Pilot.Fock.Good.destroy,
  `SpinGap.Pilot.Fock.adjoint_create,
  `SpinGap.Pilot.Fock.adjoint_destroy,
  `SpinGap.Pilot.Fock.pair_fast,
  `SpinGap.Pilot.Fock.pair_in_fast,
  `SpinGap.Pilot.Fock.Good.createPair,
  `SpinGap.Pilot.Fock.Good.destroyPair,
  `SpinGap.Pilot.Fock.part_pair,
  `SpinGap.Pilot.Fock.adjoint_pair,
  `SpinGap.Pilot.Fock.Mixed.fast,
  `SpinGap.Pilot.Fock.Mixed.weighted,
  `SpinGap.Pilot.Fock.Good.exchange,
  `SpinGap.Pilot.Fock.swap_exchange,
  `SpinGap.Pilot.Fock.adjoint_exchange,
  `SpinGap.Pilot.Fock.transfer_bound,
  `SpinGap.Pilot.Fock.pulse_mixed,
  `SpinGap.Pilot.Fock.crossing_diag,
  `SpinGap.Pilot.Fock.crossing_swap,
  `SpinGap.Pilot.Fock.vertex_swap,
  `SpinGap.Pilot.Fock.outgoing_rapid,
  `SpinGap.Pilot.Fock.scatter_mixed,
  `SpinGap.Pilot.Fock.scatter_star,
  `SpinGap.Pilot.Fock.Good.field,
  `SpinGap.Pilot.Fock.Good.tensor,
  `SpinGap.Pilot.Fock.adjoint_field,
  `SpinGap.Pilot.Fock.adjoint_tensor,
  `SpinGap.Pilot.Fock.closed_norm,
  `SpinGap.Pilot.Fock.Slot.integral,
  `SpinGap.Pilot.Fock.field_slot,
  `SpinGap.Pilot.Fock.tensor_slot,
  `SpinGap.Pilot.Fock.bracket_slot,
  `SpinGap.Pilot.Fock.form_eq_bracket,
  `SpinGap.Pilot.Fock.positive,
  `SpinGap.Pilot.Fock.basis_span,
  `SpinGap.Pilot.Fock.Good.act,
  `SpinGap.Pilot.Fock.act_adjoint,
  `SpinGap.Pilot.Fock.vector_good,
  `SpinGap.Pilot.Fock.reverse_bracket,
  `SpinGap.Pilot.Fock.matrix_entry,
  `SpinGap.Pilot.Fock.vacuum_positive,
  `SpinGap.Pilot.Fock.gram_value,
  `SpinGap.Pilot.Fock.scalar_centered,
  `SpinGap.Pilot.Fock.tensor_centered,
  `SpinGap.Pilot.Fock.field_one,
  `SpinGap.Pilot.Fock.tensor_two,
  `SpinGap.Pilot.Fock.scalar_form,
  `SpinGap.Pilot.Fock.tensor_form,
  `SpinGap.Pilot.Fock.variance,
  `SpinGap.Pilot.Fock.excited,
  `SpinGap.Pilot.Fock.realization,
  `SpinGap.Pilot.Fock.spin_coefficient]

def operators : List Name := [
  `SpinGap.Pilot.Fock.emit_symmetric,
  `SpinGap.Pilot.Fock.pair_fast,
  `SpinGap.Pilot.Fock.pair_in_fast,
  `SpinGap.Pilot.Fock.Mixed.fast,
  `SpinGap.Pilot.Fock.integrate,
  `SpinGap.Pilot.Fock.Good.createPair,
  `SpinGap.Pilot.Fock.Good.destroyPair,
  `SpinGap.Pilot.Fock.Good.exchange,
  `SpinGap.Pilot.Fock.scatter_mixed,
  `SpinGap.Pilot.Fock.pulse_mixed,
  `SpinGap.Pilot.Fock.transfer_bound,
  `SpinGap.Pilot.Fock.Good.tensor]

def adjointSteps : List Name := [
  `SpinGap.Pilot.Fock.part_emit,
  `SpinGap.Pilot.Fock.average_emit,
  `SpinGap.Pilot.Fock.integral_extract,
  `SpinGap.Pilot.Fock.overlap_absorb,
  `SpinGap.Pilot.Fock.adjoint_create,
  `SpinGap.Pilot.Fock.adjoint_pair,
  `SpinGap.Pilot.Fock.swap_exchange,
  `SpinGap.Pilot.Fock.adjoint_exchange,
  `SpinGap.Pilot.Fock.adjoint_tensor,
  `SpinGap.Pilot.Fock.act_adjoint,
  `SpinGap.Pilot.Fock.reverse_bracket]

def testSteps : List Name := [
  `SpinGap.Pilot.Fock.Slot.integral,
  `SpinGap.Pilot.Fock.closed_norm,
  `SpinGap.Pilot.Fock.bounded_linear,
  `SpinGap.Pilot.Fock.field_slot,
  `SpinGap.Pilot.Fock.tensor_slot,
  `SpinGap.Pilot.Fock.act_slot,
  `SpinGap.Pilot.Fock.bracket_slot,
  `SpinGap.Pilot.Fock.slotMap]

def positiveSteps : List Name := [
  `SpinGap.Pilot.Fock.bracket_nonnegative,
  `SpinGap.Pilot.Fock.form_eq_bracket,
  `SpinGap.Pilot.Fock.positive,
  `SpinGap.Pilot.Fock.vacuum_positive]

def excluded : List Name := [
  `SpinGap.Pilot.Reconstruction.Conditions,
  `SpinGap.Pilot.Reconstruction.Functionals.Local,
  `SpinGap.Pilot.Reconstruction.Functionals.Covariant,
  `SpinGap.Pilot.Wightman.FieldsOn.proposition_one_b,
  `SpinGap.Pilot.Wightman.FieldsOn.theorem_one,
  `SpinGap.Pilot.Wightman.FieldsOn.theorem_one_scalar,
  `SpinGap.Pilot.Wightman.FieldsOn.inequality_two_scalar,
  `SpinGap.Theory.operator_gap,
  `SpinGap.Theory.two_sided,
  `SpinGap.Pilot.Reconstruction.Functionals.operator_gap,
  `SpinGap.Pilot.Reconstruction.Functionals.operator_edges,
  `SpinGap.Pilot.Reconstruction.Functionals.theorem_one,
  `SpinGap.Pilot.Reconstruction.Functionals.inequality_two]

def verify (g : Checks) : IO Unit := do
  for n in goals do g.proof n
  let needed := operators ++ adjointSteps ++ testSteps ++ positiveSteps
  for n in needed ++ excluded do
    g.known n
  g.path `SpinGap.Pilot.Fock.Good.tensor operators excluded
  g.path `SpinGap.Pilot.Fock.reverse_bracket adjointSteps excluded
  g.path `SpinGap.Pilot.Fock.vacuum_positive
    (operators ++ adjointSteps ++ positiveSteps) (`SpinGap.Pilot.Fock.data :: excluded)
  g.path `SpinGap.Pilot.Fock.data needed
    ([`SpinGap.Pilot.Shell.ScalarForm,`SpinGap.Pilot.Shell.TensorForm] ++ excluded)
  g.path `SpinGap.Pilot.Fock.realization
    ([`SpinGap.Pilot.Fock.excited,`SpinGap.Pilot.Fock.tensor_form,
      `SpinGap.Pilot.Fock.scalar_form,`SpinGap.Pilot.Fock.tensor_two,
      `SpinGap.Pilot.Fock.square_factor,`SpinGap.Pilot.Shell.TensorForm.probe_law,
      `SpinGap.Pilot.Shell.ScalarForm.heat] ++ needed) excluded
  g.path `SpinGap.Pilot.Fock.spin_coefficient
    ([`SpinGap.Pilot.Fock.tensor_form,`SpinGap.Pilot.Shell.TensorForm.probe_law,
      `SpinGap.Pilot.Shell.gram_sub] ++ needed) excluded

end Fock

namespace Dynamics

def goals : List Name := [
  `SpinGap.Pilot.Dynamics.momentum_cons,
  `SpinGap.Pilot.Dynamics.phase_cons,
  `SpinGap.Pilot.Dynamics.phase_pair,
  `SpinGap.Pilot.Dynamics.phase_product,
  `SpinGap.Pilot.Dynamics.emit_move,
  `SpinGap.Pilot.Dynamics.creation,
  `SpinGap.Pilot.Dynamics.annihilation,
  `SpinGap.Pilot.Dynamics.create_both,
  `SpinGap.Pilot.Dynamics.destroy_both,
  `SpinGap.Pilot.Dynamics.exchange_line,
  `SpinGap.Pilot.Dynamics.channel_move,
  `SpinGap.Pilot.Dynamics.act_move,
  `SpinGap.Pilot.Dynamics.word_move,
  `SpinGap.Pilot.Dynamics.invariant,
  `SpinGap.Pilot.Dynamics.bracket_move,
  `SpinGap.Pilot.Dynamics.stationary,
  `SpinGap.Pilot.Dynamics.coefficient_eq,
  `SpinGap.Pilot.Dynamics.bracket_finite,
  `SpinGap.Pilot.Dynamics.total_cont,
  `SpinGap.Pilot.Dynamics.add_floor,
  `SpinGap.Pilot.Dynamics.mass_floor,
  `SpinGap.Pilot.Dynamics.total_bounds,
  `SpinGap.Pilot.Dynamics.total_future,
  `SpinGap.Pilot.Dynamics.nonempty_floor,
  `SpinGap.Pilot.Dynamics.modes_integrable,
  `SpinGap.Pilot.Dynamics.char_integrable,
  `SpinGap.Pilot.Dynamics.read_char,
  `SpinGap.Pilot.Dynamics.char_zero_iff,
  `SpinGap.Pilot.Dynamics.law_finite,
  `SpinGap.Pilot.Dynamics.part_law,
  `SpinGap.Pilot.Dynamics.diagonal_law,
  `SpinGap.Pilot.Dynamics.diagonal_read,
  `SpinGap.Pilot.Dynamics.avoids,
  `SpinGap.Pilot.Dynamics.forward,
  `SpinGap.Pilot.Dynamics.gap,
  `SpinGap.Pilot.Dynamics.cutoff,
  `SpinGap.Pilot.Dynamics.spin_zero,
  `SpinGap.Pilot.Dynamics.continuum,
  `SpinGap.Pilot.Dynamics.threshold,
  `SpinGap.Pilot.Dynamics.edges,
  `SpinGap.Pilot.Dynamics.optimal,
  `SpinGap.Pilot.Dynamics.one_split,
  `SpinGap.Pilot.Dynamics.perpendicular,
  `SpinGap.Pilot.Dynamics.transverse,
  `SpinGap.Pilot.Dynamics.halves,
  `SpinGap.Pilot.Dynamics.two_split,
  `SpinGap.Pilot.Dynamics.active_weight,
  `SpinGap.Pilot.Dynamics.active_one,
  `SpinGap.Pilot.Dynamics.trace_identity,
  `SpinGap.Pilot.Dynamics.active_vertex,
  `SpinGap.Pilot.Dynamics.active_two,
  `SpinGap.Pilot.Dynamics.active_vacuum,
  `SpinGap.Pilot.Dynamics.region_closed,
  `SpinGap.Pilot.Dynamics.in_region,
  `SpinGap.Pilot.Dynamics.detects,
  `SpinGap.Pilot.Dynamics.joint,
  `SpinGap.Pilot.Dynamics.six_iff,
  `SpinGap.Pilot.Dynamics.joint_support,
  `SpinGap.Pilot.Dynamics.translation_l1,
  `SpinGap.Pilot.Dynamics.vanishing,
  `SpinGap.Pilot.Dynamics.offset_small,
  `SpinGap.Pilot.Dynamics.offset_flip,
  `SpinGap.Pilot.Dynamics.shell_integral,
  `SpinGap.Pilot.Dynamics.shell_integrable,
  `SpinGap.Pilot.Dynamics.one_decay,
  `SpinGap.Pilot.Dynamics.move_quick,
  `SpinGap.Pilot.Dynamics.tail_decay,
  `SpinGap.Pilot.Dynamics.sector_decay,
  `SpinGap.Pilot.Dynamics.bracket_limit,
  `SpinGap.Pilot.Dynamics.cluster,
  `SpinGap.Pilot.Dynamics.sequence,
  `SpinGap.Pilot.Dynamics.conditions_iff,
  `SpinGap.Pilot.Dynamics.clusters,
  `SpinGap.Pilot.Dynamics.vacuum_tests,
  `SpinGap.Pilot.Dynamics.projection,
  `SpinGap.Pilot.Dynamics.six_projection,
  `SpinGap.Pilot.Dynamics.realization]

def translationSteps : List Name := [
  `SpinGap.Pilot.Dynamics.creation,
  `SpinGap.Pilot.Dynamics.annihilation,
  `SpinGap.Pilot.Dynamics.create_both,
  `SpinGap.Pilot.Dynamics.destroy_both,
  `SpinGap.Pilot.Dynamics.exchange_line,
  `SpinGap.Pilot.Dynamics.act_move,
  `SpinGap.Pilot.Dynamics.word_move]

def spectralSteps : List Name := [
  `SpinGap.Pilot.Dynamics.coefficient_eq,
  `SpinGap.Pilot.Dynamics.bracket_finite,
  `SpinGap.Pilot.Dynamics.add_floor,
  `SpinGap.Pilot.Dynamics.mass_floor,
  `SpinGap.Pilot.Dynamics.part_law,
  `SpinGap.Pilot.Dynamics.diagonal_read,
  `SpinGap.Pilot.Dynamics.read_char,
  `SpinGap.Pilot.Dynamics.avoids,
  `SpinGap.Pilot.Dynamics.total_bounds]

def clusterSteps : List Name := [
  `SpinGap.Pilot.Dynamics.translation_l1,
  `SpinGap.Pilot.Dynamics.vanishing,
  `SpinGap.Pilot.Dynamics.offset_small,
  `SpinGap.Pilot.Dynamics.offset_flip,
  `SpinGap.Pilot.Dynamics.shell_integrable,
  `SpinGap.Pilot.Dynamics.one_decay,
  `SpinGap.Pilot.Dynamics.sector_decay,
  `SpinGap.Pilot.Dynamics.tail_decay,
  `SpinGap.Pilot.Dynamics.bracket_limit]

def activeSteps : List Name := [
  `SpinGap.Pilot.Dynamics.active_vacuum,
  `SpinGap.Pilot.Dynamics.active_one,
  `SpinGap.Pilot.Dynamics.active_weight,
  `SpinGap.Pilot.Dynamics.one_split,
  `SpinGap.Pilot.Dynamics.two_split,
  `SpinGap.Pilot.Dynamics.transverse,
  `SpinGap.Pilot.Dynamics.active_two,
  `SpinGap.Pilot.Dynamics.trace_identity,
  `SpinGap.Pilot.Dynamics.active_vertex,
  `SpinGap.Pilot.Dynamics.detects,
  `SpinGap.Pilot.Dynamics.char_zero_iff]

def comparisonSteps : List Name := [
  `SpinGap.Pilot.Dynamics.cutoff,
  `SpinGap.Pilot.Dynamics.threshold,
  `SpinGap.Pilot.Dynamics.edges,
  `SpinGap.Pilot.Dynamics.optimal,
  `SpinGap.Pilot.Fock.spin_coefficient,
  `SpinGap.Pilot.Fock.scalar_form,
  `SpinGap.Pilot.Fock.tensor_form,
  `SpinGap.Pilot.Shell.mass_continuum,
  `SpinGap.Pilot.Shell.pair_cut,
  `SpinGap.Pilot.Dynamics.continuum]

def excluded : List Name := [
  `SpinGap.Pilot.Reconstruction.Conditions,
  `SpinGap.Pilot.Reconstruction.Functionals.Local,
  `SpinGap.Pilot.Reconstruction.Functionals.Covariant,
  `SpinGap.Pilot.Wightman.FieldsOn.proposition_one_b,
  `SpinGap.Pilot.Wightman.FieldsOn.theorem_one,
  `SpinGap.Pilot.Wightman.FieldsOn.theorem_one_scalar,
  `SpinGap.Pilot.Wightman.FieldsOn.inequality_two_scalar,
  `SpinGap.Theory.operator_gap,
  `SpinGap.Theory.two_sided,
  `SpinGap.Pilot.Reconstruction.Functionals.operator_gap,
  `SpinGap.Pilot.Reconstruction.Functionals.operator_edges,
  `SpinGap.Pilot.Reconstruction.Functionals.theorem_one,
  `SpinGap.Pilot.Reconstruction.Functionals.inequality_two,
  `SpinGap.Pilot.Shell.operator_saturation,
  `SpinGap.Pilot.Shell.best_constant,
  `SpinGap.Pilot.Shell.TensorForm.threshold,
  `SpinGap.Pilot.Shell.TensorForm.continuum]

def verify (g : Checks) : IO Unit := do
  for n in goals do g.proof n
  let needed := translationSteps ++ spectralSteps ++ clusterSteps ++ activeSteps ++ comparisonSteps
  for n in needed ++ excluded do
    g.known n
  g.path `SpinGap.Pilot.Dynamics.invariant translationSteps excluded
  g.path `SpinGap.Pilot.Dynamics.forward (translationSteps ++ spectralSteps) excluded
  g.path `SpinGap.Pilot.Dynamics.sequence (translationSteps ++ clusterSteps) excluded
  g.path `SpinGap.Pilot.Dynamics.joint_support
    (translationSteps ++ spectralSteps ++ activeSteps) excluded
  g.path `SpinGap.Pilot.Dynamics.six_projection
    ([`SpinGap.Pilot.Last.VacuumTests.excluded,`SpinGap.Pilot.Dynamics.sequence,
      `SpinGap.Pilot.Dynamics.joint] ++ activeSteps ++ spectralSteps ++ clusterSteps)
    (excluded.erase `SpinGap.Pilot.Reconstruction.Functionals.Covariant)
  g.path `SpinGap.Pilot.Dynamics.realization needed excluded

end Dynamics

namespace Covariance

def goals : List Name := [
  `SpinGap.Pilot.Covariance.block_det,
  `SpinGap.Pilot.Covariance.det_comp,
  `SpinGap.Pilot.Covariance.linear_mul,
  `SpinGap.Pilot.Covariance.quad_four,
  `SpinGap.Pilot.Covariance.four_rotate,
  `SpinGap.Pilot.Covariance.rotate_bijective,
  `SpinGap.Pilot.Covariance.rotate_cont,
  `SpinGap.Pilot.Covariance.energy_strict,
  `SpinGap.Pilot.Covariance.d_four,
  `SpinGap.Pilot.Covariance.tangent_spec,
  `SpinGap.Pilot.Covariance.d_rotate,
  `SpinGap.Pilot.Covariance.det_normal,
  `SpinGap.Pilot.Covariance.det_extend,
  `SpinGap.Pilot.Covariance.det_adapted,
  `SpinGap.Pilot.Covariance.jacobian,
  `SpinGap.Pilot.Covariance.density,
  `SpinGap.Pilot.Covariance.integral_rotate,
  `SpinGap.Pilot.Covariance.rotate_preserves,
  `SpinGap.Pilot.Covariance.dual_point,
  `SpinGap.Pilot.Covariance.dual_pair,
  `SpinGap.Pilot.Covariance.dual_transfer,
  `SpinGap.Pilot.Covariance.event_map,
  `SpinGap.Pilot.Covariance.event_orthogonal,
  `SpinGap.Pilot.Covariance.response_frame,
  `SpinGap.Pilot.Covariance.blend_axes,
  `SpinGap.Pilot.Covariance.expand_four,
  `SpinGap.Pilot.Covariance.bilinear_of_axes,
  `SpinGap.Pilot.Covariance.blend_action,
  `SpinGap.Pilot.Covariance.complex_blend,
  `SpinGap.Pilot.Covariance.transform_basis,
  `SpinGap.Pilot.Covariance.transform_tensor,
  `SpinGap.Pilot.Covariance.transform_blend,
  `SpinGap.Pilot.Covariance.transform_mul,
  `SpinGap.Pilot.Covariance.transform_one,
  `SpinGap.Pilot.Covariance.transform_adj,
  `SpinGap.Pilot.Covariance.boost_tensor,
  `SpinGap.Pilot.Covariance.component_span,
  `SpinGap.Pilot.Covariance.pair_contract,
  `SpinGap.Pilot.Covariance.component_boost,
  `SpinGap.Pilot.Covariance.symbol_frame,
  `SpinGap.Pilot.Covariance.mink_axis,
  `SpinGap.Pilot.Covariance.line_axis,
  `SpinGap.Pilot.Covariance.symbol_out,
  `SpinGap.Pilot.Covariance.symbol_cross,
  `SpinGap.Pilot.Covariance.blend_symbol,
  `SpinGap.Pilot.Covariance.blend_vertex,
  `SpinGap.Pilot.Covariance.blend_cross,
  `SpinGap.Pilot.Covariance.transform_outgoing,
  `SpinGap.Pilot.Covariance.transform_incoming,
  `SpinGap.Pilot.Covariance.transform_scatter,
  `SpinGap.Pilot.Covariance.emit_family,
  `SpinGap.Pilot.Covariance.emit_frame,
  `SpinGap.Pilot.Covariance.absorb_frame,
  `SpinGap.Pilot.Covariance.field_match,
  `SpinGap.Pilot.Covariance.pair_out,
  `SpinGap.Pilot.Covariance.pair_in,
  `SpinGap.Pilot.Covariance.pair_mixed,
  `SpinGap.Pilot.Covariance.act_sum,
  `SpinGap.Pilot.Covariance.transform_sum,
  `SpinGap.Pilot.Covariance.tensor_match,
  `SpinGap.Pilot.Covariance.channel_match,
  `SpinGap.Pilot.Covariance.act_match,
  `SpinGap.Pilot.Covariance.vector_frame,
  `SpinGap.Pilot.Covariance.homogeneous,
  `SpinGap.Pilot.Covariance.split_frame,
  `SpinGap.Pilot.Covariance.invariant,
  `SpinGap.Pilot.Covariance.covariance,
  `SpinGap.Pilot.Covariance.conditions_iff,
  `SpinGap.Pilot.Covariance.spectral,
  `SpinGap.Pilot.Covariance.six,
  `SpinGap.Pilot.Covariance.mixed,
  `SpinGap.Pilot.Covariance.unique,
  `SpinGap.Pilot.Covariance.spectrum,
  `SpinGap.Pilot.Covariance.cyclic,
  `SpinGap.Pilot.Covariance.sampled,
  `SpinGap.Pilot.Covariance.generator_span,
  `SpinGap.Pilot.Covariance.charge_iff,
  `SpinGap.Pilot.Covariance.saturation,
  `SpinGap.Pilot.Covariance.realization]

def measureSteps : List Name := [
  `SpinGap.Pilot.Covariance.rotate_bijective,
  `SpinGap.Pilot.Covariance.four_rotate,
  `SpinGap.Pilot.Covariance.d_four,
  `SpinGap.Pilot.Covariance.tangent_spec,
  `SpinGap.Pilot.Covariance.d_rotate,
  `SpinGap.Pilot.Covariance.det_adapted,
  `SpinGap.Pilot.Covariance.block_det,
  `SpinGap.Pilot.Covariance.jacobian,
  `SpinGap.Pilot.Covariance.density]

def labelSteps : List Name := [
  `SpinGap.Pilot.Covariance.transform_one,
  `SpinGap.Pilot.Covariance.transform_mul,
  `SpinGap.Pilot.Covariance.blend_action,
  `SpinGap.Pilot.Covariance.transform_adj]

def wordSteps : List Name := [
  `SpinGap.Pilot.Covariance.vector_frame,
  `SpinGap.Pilot.Covariance.act_match,
  `SpinGap.Pilot.Covariance.field_match,
  `SpinGap.Pilot.Covariance.pair_out,
  `SpinGap.Pilot.Covariance.pair_in,
  `SpinGap.Pilot.Covariance.pair_mixed,
  `SpinGap.Pilot.Covariance.tensor_match,
  `SpinGap.Pilot.Covariance.absorb_frame,
  `SpinGap.Pilot.Covariance.emit_frame,
  `SpinGap.Pilot.Covariance.integral_rotate,
  `SpinGap.Pilot.Covariance.transform_incoming,
  `SpinGap.Pilot.Covariance.transform_outgoing,
  `SpinGap.Pilot.Covariance.transform_scatter,
  `SpinGap.Pilot.Covariance.symbol_frame,
  `SpinGap.Pilot.Covariance.response_frame,
  `SpinGap.Pilot.Covariance.event_map]

def spectralSteps : List Name := [
  `SpinGap.Pilot.Covariance.covariance,
  `SpinGap.Pilot.Dynamics.sequence,
  `SpinGap.Pilot.Dynamics.forward,
  `SpinGap.Pilot.Dynamics.six_iff,
  `SpinGap.Pilot.Dynamics.joint,
  `SpinGap.Pilot.Dynamics.projection,
  `SpinGap.Pilot.Covariance.spectral,
  `SpinGap.Pilot.Covariance.sampled,
  `SpinGap.Pilot.Reeh.Spectrum.sampled_total]

def excluded : List Name := [
  `SpinGap.Pilot.Wightman.FieldsOn.proposition_one_b,
  `SpinGap.Pilot.Wightman.FieldsOn.theorem_one,
  `SpinGap.Pilot.Wightman.FieldsOn.theorem_one_scalar,
  `SpinGap.Pilot.Wightman.FieldsOn.inequality_two_scalar,
  `SpinGap.Theory.operator_gap,
  `SpinGap.Theory.two_sided,
  `SpinGap.Pilot.Reconstruction.Functionals.theorem_one,
  `SpinGap.Pilot.Reconstruction.Functionals.inequality_two,
  `SpinGap.Pilot.Shell.operator_saturation,
  `SpinGap.Pilot.Covariance.charge_iff,
  `SpinGap.Pilot.Covariance.saturation]

def verify (g : Checks) : IO Unit := do
  for n in goals do g.proof n
  let needed := measureSteps ++ labelSteps ++ wordSteps
  for n in needed ++ spectralSteps ++ excluded do
    g.known n
  g.path `SpinGap.Pilot.Covariance.rotate_preserves measureSteps excluded
  g.path `SpinGap.Pilot.Covariance.integral_rotate measureSteps excluded
  g.path `SpinGap.Pilot.Covariance.covariance needed
    ([`SpinGap.Pilot.Reconstruction.Conditions,
      `SpinGap.Pilot.Reconstruction.Functionals.Local] ++ excluded)
  g.path `SpinGap.Pilot.Covariance.realization
    ([`SpinGap.Pilot.Covariance.component_span,`SpinGap.Pilot.Covariance.component_boost,
      `SpinGap.Pilot.Covariance.boost_tensor,`SpinGap.Pilot.Dynamics.edges] ++ needed ++
      (spectralSteps.erase `SpinGap.Pilot.Dynamics.six_iff)) excluded
  g.path `SpinGap.Pilot.Covariance.six
    [`SpinGap.Pilot.Dynamics.six_iff,`SpinGap.Pilot.Covariance.covariance] excluded
  g.path `SpinGap.Pilot.Covariance.saturation
    [`SpinGap.Pilot.Covariance.covariance,`SpinGap.Pilot.Covariance.multiplet,
     `SpinGap.Pilot.Covariance.charge_iff,`SpinGap.Pilot.Shell.operator_saturation,
     `SpinGap.Pilot.Fock.scalar_form,`SpinGap.Pilot.Fock.tensor_form] []

end Covariance

namespace Causal

def goals : List Name := [
  `SpinGap.Pilot.Causal.damp_bound,
  `SpinGap.Pilot.Causal.damp_rapid,
  `SpinGap.Pilot.Causal.damp_int,
  `SpinGap.Pilot.Causal.signs,
  `SpinGap.Pilot.Causal.plus_minus,
  `SpinGap.Pilot.Causal.kernel_bound,
  `SpinGap.Pilot.Causal.linear_bound,
  `SpinGap.Pilot.Causal.damp_moment,
  `SpinGap.Pilot.Causal.kernel_int,
  `SpinGap.Pilot.Causal.wedge_open,
  `SpinGap.Pilot.Causal.wedge_convex,
  `SpinGap.Pilot.Causal.reciprocal,
  `SpinGap.Pilot.Causal.kernel_deriv,
  `SpinGap.Pilot.Causal.control,
  `SpinGap.Pilot.Causal.path_diff,
  `SpinGap.Pilot.Causal.path_analytic,
  `SpinGap.Pilot.Causal.coordinates,
  `SpinGap.Pilot.Causal.real_path,
  `SpinGap.Pilot.Causal.constant_path,
  `SpinGap.Pilot.Causal.arg_wedge,
  `SpinGap.Pilot.Causal.turn_bound,
  `SpinGap.Pilot.Causal.turned_bound,
  `SpinGap.Pilot.Causal.turned_cont,
  `SpinGap.Pilot.Causal.turned_real,
  `SpinGap.Pilot.Causal.prop_cont,
  `SpinGap.Pilot.Causal.direction,
  `SpinGap.Pilot.Causal.coordinates_phase,
  `SpinGap.Pilot.Causal.prop_path,
  `SpinGap.Pilot.Causal.prop_turn,
  `SpinGap.Pilot.Causal.margin_pos,
  `SpinGap.Pilot.Causal.uniform_margin,
  `SpinGap.Pilot.Causal.prop_bound,
  `SpinGap.Pilot.Causal.prop_opposite,
  `SpinGap.Pilot.Causal.boundary,
  `SpinGap.Pilot.Causal.position_limit,
  `SpinGap.Pilot.Causal.opposite_wave,
  `SpinGap.Pilot.Causal.pair_int,
  `SpinGap.Pilot.Causal.position_eq,
  `SpinGap.Pilot.Causal.damp_unit,
  `SpinGap.Pilot.Causal.momentum_limit,
  `SpinGap.Pilot.Causal.pauli_jordan,
  `SpinGap.Pilot.Causal.reverse_response,
  `SpinGap.Pilot.Causal.diff_support,
  `SpinGap.Pilot.Causal.crossing_symmetry,
  `SpinGap.Pilot.Causal.create_add,
  `SpinGap.Pilot.Causal.create_scale,
  `SpinGap.Pilot.Causal.destroy_add,
  `SpinGap.Pilot.Causal.destroy_scale,
  `SpinGap.Pilot.Causal.tail_create,
  `SpinGap.Pilot.Causal.tail_destroy,
  `SpinGap.Pilot.Causal.commute_create,
  `SpinGap.Pilot.Causal.two_fixed,
  `SpinGap.Pilot.Causal.commute_destroy,
  `SpinGap.Pilot.Causal.normal_order,
  `SpinGap.Pilot.Causal.ordered,
  `SpinGap.Pilot.Causal.normal_swap,
  `SpinGap.Pilot.Causal.field_commutator,
  `SpinGap.Pilot.Causal.field_local,
  `SpinGap.Pilot.Causal.scalar_local,
  `SpinGap.Pilot.Causal.microcausality]

def pathSteps : List Name := [
  `SpinGap.Pilot.Covariance.integral_rotate,
  `SpinGap.Pilot.Covariance.jacobian,
  `SpinGap.Pilot.Causal.coordinates,
  `SpinGap.Pilot.Causal.real_path,
  `SpinGap.Pilot.Causal.constant_path,
  `SpinGap.Pilot.Causal.path_analytic,
  `SpinGap.Pilot.Causal.path_diff,
  `SpinGap.Pilot.Causal.control,
  `SpinGap.Pilot.Causal.kernel_deriv,
  `SpinGap.Pilot.Causal.damp_moment,
  `SpinGap.Pilot.Causal.damp_bound,
  `SpinGap.Pilot.Causal.wedge_convex,
  `SpinGap.Pilot.Tensor.positive_identity,
  `SpinGap.Pilot.Causal.prop_turn,
  `SpinGap.Pilot.Causal.arg_wedge,
  `SpinGap.Pilot.Causal.direction,
  `SpinGap.Pilot.Causal.coordinates_phase,
  `SpinGap.Pilot.Causal.turned_cont,
  `SpinGap.Pilot.Causal.turned_real]

def distributionSteps : List Name := [
  `SpinGap.Pilot.Causal.boundary,
  `SpinGap.Pilot.Causal.prop_bound,
  `SpinGap.Pilot.Causal.turned_bound,
  `SpinGap.Pilot.Causal.uniform_margin,
  `SpinGap.Pilot.Causal.position_limit,
  `SpinGap.Pilot.Causal.position_eq,
  `SpinGap.Pilot.Causal.pair_int,
  `SpinGap.Pilot.Causal.momentum_limit]

def operatorSteps : List Name := [
  `SpinGap.Pilot.Causal.pauli_jordan,
  `SpinGap.Pilot.Causal.diff_support,
  `SpinGap.Pilot.Causal.reverse_response,
  `SpinGap.Pilot.Causal.crossing_symmetry,
  `SpinGap.Pilot.Reeh.response_convolution,
  `SpinGap.Pilot.Causal.commute_create,
  `SpinGap.Pilot.Causal.commute_destroy,
  `SpinGap.Pilot.Causal.normal_order,
  `SpinGap.Pilot.Causal.ordered,
  `SpinGap.Pilot.Causal.normal_swap,
  `SpinGap.Pilot.Causal.field_commutator,
  `SpinGap.Pilot.Causal.field_local,
  `SpinGap.Pilot.Fock.matrix_entry]

def excluded : List Name := [
  `SpinGap.Pilot.Reconstruction.Conditions,
  `SpinGap.Pilot.Reconstruction.Functionals.Local,
  `SpinGap.Pilot.Covariance.covariance,
  `SpinGap.Pilot.Covariance.conditions_iff,
  `SpinGap.Pilot.Covariance.saturation,
  `SpinGap.Pilot.Covariance.charge_iff,
  `SpinGap.Pilot.Reeh.Spectrum.reeh_schlieder,
  `SpinGap.Pilot.Wightman.FieldsOn.proposition_one_b,
  `SpinGap.Theory.operator_gap]

def verify (g : Checks) : IO Unit := do
  for n in goals do g.proof n
  let needed := pathSteps ++ distributionSteps
  for n in needed ++ operatorSteps ++ excluded do
    g.known n
  g.path `SpinGap.Pilot.Causal.boundary pathSteps excluded
  g.path `SpinGap.Pilot.Causal.pauli_jordan needed excluded
  g.path `SpinGap.Pilot.Causal.scalar_local (needed ++ operatorSteps) excluded
  g.path `SpinGap.Pilot.Causal.microcausality
    ([`SpinGap.Pilot.Causal.scalar_local] ++ needed ++ operatorSteps) excluded

end Causal

namespace Locality

def goals : List Name := [
  `SpinGap.Pilot.Locality.part_rapid,
  `SpinGap.Pilot.Locality.parts,
  `SpinGap.Pilot.Locality.bracket_rapid,
  `SpinGap.Pilot.Locality.head_pair,
  `SpinGap.Pilot.Locality.bracket_integral,
  `SpinGap.Pilot.Locality.bracket_emit,
  `SpinGap.Pilot.Locality.bracket_absorb,
  `SpinGap.Pilot.Locality.bracket_create,
  `SpinGap.Pilot.Locality.bracket_destroy,
  `SpinGap.Pilot.Locality.produce_rapid,
  `SpinGap.Pilot.Locality.remove_rapid,
  `SpinGap.Pilot.Locality.interchange_rapid,
  `SpinGap.Pilot.Locality.produce_swap,
  `SpinGap.Pilot.Locality.remove_swap,
  `SpinGap.Pilot.Locality.weigh_eq,
  `SpinGap.Pilot.Locality.weigh_swap,
  `SpinGap.Pilot.Locality.weigh_add,
  `SpinGap.Pilot.Locality.weigh_sub,
  `SpinGap.Pilot.Locality.row_growth,
  `SpinGap.Pilot.Locality.scatter_growth,
  `SpinGap.Pilot.Locality.bracket_out,
  `SpinGap.Pilot.Locality.bracket_in,
  `SpinGap.Pilot.Locality.bracket_mixed,
  `SpinGap.Pilot.Locality.bracket_tensor,
  `SpinGap.Pilot.Locality.read_cc,
  `SpinGap.Pilot.Locality.read_dd,
  `SpinGap.Pilot.Locality.read_cd,
  `SpinGap.Pilot.Locality.normal_good,
  `SpinGap.Pilot.Locality.read_normal,
  `SpinGap.Pilot.Locality.branch_sum,
  `SpinGap.Pilot.Locality.weight_rapid,
  `SpinGap.Pilot.Locality.normal_symbol,
  `SpinGap.Pilot.Locality.vertex_bounded,
  `SpinGap.Pilot.Locality.multiply_branches,
  `SpinGap.Pilot.Locality.tensor_symbol,
  `SpinGap.Pilot.Locality.evaluate_add,
  `SpinGap.Pilot.Locality.evaluate_sub,
  `SpinGap.Pilot.Locality.evaluate_scale,
  `SpinGap.Pilot.Locality.Valid.add,
  `SpinGap.Pilot.Locality.Valid.sub,
  `SpinGap.Pilot.Locality.Valid.scale,
  `SpinGap.Pilot.Locality.spike_response,
  `SpinGap.Pilot.Locality.center_bound,
  `SpinGap.Pilot.Locality.lower_negative,
  `SpinGap.Pilot.Locality.poly_growth,
  `SpinGap.Pilot.Locality.product_bounded,
  `SpinGap.Pilot.Locality.phase_bounded,
  `SpinGap.Pilot.Locality.cutoff_bound,
  `SpinGap.Pilot.Locality.cutoff_limit,
  `SpinGap.Pilot.Locality.cutoff_symbol,
  `SpinGap.Pilot.Locality.weigh_limit,
  `SpinGap.Pilot.Locality.normal_limit,
  `SpinGap.Pilot.Locality.canonical_valid,
  `SpinGap.Pilot.Locality.product_deriv,
  `SpinGap.Pilot.Locality.canonical_vertex,
  `SpinGap.Pilot.Locality.canonical_phase,
  `SpinGap.Pilot.Locality.raw_integrable,
  `SpinGap.Pilot.Locality.weigh_smear,
  `SpinGap.Pilot.Locality.evaluate_smear,
  `SpinGap.Pilot.Locality.separate_symm,
  `SpinGap.Pilot.Locality.spike_compact,
  `SpinGap.Pilot.Locality.spike_support,
  `SpinGap.Pilot.Locality.apart_nhds,
  `SpinGap.Pilot.Locality.spike_apart,
  `SpinGap.Pilot.Locality.point_agrees,
  `SpinGap.Pilot.Locality.vertex_agrees,
  `SpinGap.Pilot.Locality.stress_agrees,
  `SpinGap.Pilot.Locality.scalar_commutes,
  `SpinGap.Pilot.Locality.normal_bracket,
  `SpinGap.Pilot.Locality.commute_products,
  `SpinGap.Pilot.Locality.commute_stress,
  `SpinGap.Pilot.Locality.stress_scalar,
  `SpinGap.Pilot.Locality.all_commute,
  `SpinGap.Pilot.Locality.stress_stress,
  `SpinGap.Pilot.Locality.channel_local,
  `SpinGap.Pilot.Locality.act_local,
  `SpinGap.Pilot.Locality.locality,
  `SpinGap.Pilot.Locality.conditions,
  `SpinGap.Pilot.Locality.basic,
  `SpinGap.Pilot.Locality.klein_gordon,
  `SpinGap.Pilot.Locality.symmetric,
  `SpinGap.Pilot.Locality.conserved,
  `SpinGap.Pilot.Locality.normalization_iff,
  `SpinGap.Pilot.Locality.realization]

def pointSteps : List Name := [
  `SpinGap.Pilot.Locality.normal_limit,
  `SpinGap.Pilot.Locality.weigh_limit,
  `SpinGap.Pilot.Locality.cutoff_limit,
  `SpinGap.Pilot.Locality.cutoff_bound,
  `SpinGap.Pilot.Locality.center_bound,
  `SpinGap.Pilot.Locality.spike_response,
  `SpinGap.Pilot.Locality.normal_symbol,
  `SpinGap.Pilot.Locality.read_normal,
  `SpinGap.Pilot.Locality.read_cd,
  `SpinGap.Pilot.Locality.read_cc,
  `SpinGap.Pilot.Locality.read_dd,
  `SpinGap.Pilot.Locality.weight_rapid,
  `SpinGap.Pilot.Locality.produce_rapid,
  `SpinGap.Pilot.Locality.interchange_rapid,
  `SpinGap.Pilot.Locality.remove_rapid,
  `SpinGap.Pilot.Locality.bracket_rapid,
  `SpinGap.Pilot.Locality.bracket_emit,
  `SpinGap.Pilot.Locality.bracket_absorb,
  `SpinGap.Pilot.Reeh.response_center,
  `SpinGap.Pilot.Shell.response_partial]

def vertexSteps : List Name := [
  `SpinGap.Pilot.Locality.canonical_vertex,
  `SpinGap.Pilot.Locality.product_deriv,
  `SpinGap.Pilot.Locality.vertex_agrees,
  `SpinGap.Pilot.Locality.point_agrees,
  `SpinGap.Pilot.Locality.spike_apart,
  `SpinGap.Pilot.Locality.spike_support,
  `SpinGap.Pilot.Locality.evaluate_smear,
  `SpinGap.Pilot.Locality.raw_integrable,
  `SpinGap.Pilot.Locality.tensor_symbol,
  `SpinGap.Pilot.Locality.bracket_tensor,
  `SpinGap.Pilot.Locality.bracket_mixed,
  `SpinGap.Pilot.Locality.bracket_in,
  `SpinGap.Pilot.Locality.bracket_out]

def localSteps : List Name := [
  `SpinGap.Pilot.Locality.stress_agrees,
  `SpinGap.Pilot.Locality.commute_products,
  `SpinGap.Pilot.Locality.commute_stress,
  `SpinGap.Pilot.Locality.normal_bracket,
  `SpinGap.Pilot.Locality.stress_scalar,
  `SpinGap.Pilot.Locality.all_commute,
  `SpinGap.Pilot.Locality.scalar_commutes,
  `SpinGap.Pilot.Causal.field_local,
  `SpinGap.Pilot.Causal.pauli_jordan,
  `SpinGap.Pilot.Causal.ordered]

def excluded : List Name := [
  `SpinGap.Pilot.Covariance.conditions_iff,
  `SpinGap.Pilot.Covariance.charge_iff,
  `SpinGap.Pilot.Covariance.saturation,
  `SpinGap.Pilot.Wightman.FieldsOn.proposition_one_b,
  `SpinGap.Pilot.Wightman.FieldsOn.theorem_one,
  `SpinGap.Theory.operator_gap,
  `SpinGap.Pilot.Reeh.Spectrum.reeh_schlieder,
  `SpinGap.Pilot.Locality.normalization_iff]

def verify (g : Checks) : IO Unit := do
  for n in goals do g.proof n
  let steps := pointSteps ++ vertexSteps
  for n in steps ++ localSteps ++ excluded do
    g.known n
  g.path `SpinGap.Pilot.Locality.stress_agrees steps
    ([`SpinGap.Pilot.Reconstruction.Functionals.Local,`SpinGap.Pilot.Causal.field_local] ++ excluded)
  g.path `SpinGap.Pilot.Locality.stress_stress (steps ++ localSteps) excluded
  g.path `SpinGap.Pilot.Locality.locality
    ([`SpinGap.Pilot.Locality.act_local,`SpinGap.Pilot.Locality.channel_local] ++ steps ++ localSteps) excluded
  g.path `SpinGap.Pilot.Locality.conditions
    [`SpinGap.Pilot.Locality.locality,`SpinGap.Pilot.Covariance.covariance,
     `SpinGap.Pilot.Dynamics.forward,`SpinGap.Pilot.Dynamics.cluster]
    (excluded.erase `SpinGap.Pilot.Covariance.conditions_iff)
  g.path `SpinGap.Pilot.Locality.realization
    [`SpinGap.Pilot.Locality.conditions,`SpinGap.Pilot.Locality.stress,
     `SpinGap.Pilot.Covariance.multiplet,`SpinGap.Pilot.Fock.excited,
     `SpinGap.Pilot.Dynamics.edges,`SpinGap.Pilot.Locality.normalization_iff]
    [`SpinGap.Pilot.Covariance.saturation]

end Locality

namespace Normalization

def goals : List Name := [
  `SpinGap.Pilot.Normalization.osc_cont,
  `SpinGap.Pilot.Normalization.osc_norm,
  `SpinGap.Pilot.Normalization.osc_add,
  `SpinGap.Pilot.Normalization.time_profile,
  `SpinGap.Pilot.Normalization.time_bound,
  `SpinGap.Pilot.Normalization.time_cont,
  `SpinGap.Pilot.Normalization.time_zero,
  `SpinGap.Pilot.Normalization.pos_measure,
  `SpinGap.Pilot.Normalization.wave_pos,
  `SpinGap.Pilot.Normalization.response_window,
  `SpinGap.Pilot.Normalization.profile_at,
  `SpinGap.Pilot.Normalization.space_inverse,
  `SpinGap.Pilot.Normalization.space_coordinates,
  `SpinGap.Pilot.Normalization.space_cont,
  `SpinGap.Pilot.Normalization.space_int,
  `SpinGap.Pilot.Normalization.profile_int,
  `SpinGap.Pilot.Normalization.space_mass,
  `SpinGap.Pilot.Normalization.radius_one,
  `SpinGap.Pilot.Normalization.radius_pos,
  `SpinGap.Pilot.Normalization.fits,
  `SpinGap.Pilot.Normalization.center,
  `SpinGap.Pilot.Normalization.contracted,
  `SpinGap.Pilot.Normalization.dual_space,
  `SpinGap.Pilot.Normalization.cancel_volume,
  `SpinGap.Pilot.Normalization.sample_bound,
  `SpinGap.Pilot.Normalization.sample_limit,
  `SpinGap.Pilot.Normalization.constant_weight,
  `SpinGap.Pilot.Normalization.weight_le,
  `SpinGap.Pilot.Normalization.Chart.average_eq,
  `SpinGap.Pilot.Normalization.mass_nonneg,
  `SpinGap.Pilot.Normalization.envelope_nonneg,
  `SpinGap.Pilot.Normalization.slice_le,
  `SpinGap.Pilot.Normalization.Chart.slice_cont,
  `SpinGap.Pilot.Normalization.Chart.average_cont,
  `SpinGap.Pilot.Normalization.Chart.average_limit,
  `SpinGap.Pilot.Normalization.Chart.average_majorant,
  `SpinGap.Pilot.Normalization.Chart.limit,
  `SpinGap.Pilot.Normalization.Chart.vertex_limit,
  `SpinGap.Pilot.Normalization.energy_neg,
  `SpinGap.Pilot.Normalization.pair_zero,
  `SpinGap.Pilot.Normalization.mixed_value,
  `SpinGap.Pilot.Normalization.out_limit,
  `SpinGap.Pilot.Normalization.in_limit,
  `SpinGap.Pilot.Normalization.mixed_limit,
  `SpinGap.Pilot.Normalization.energy_fast,
  `SpinGap.Pilot.Normalization.bracket_energy,
  `SpinGap.Pilot.Normalization.charge_limit,
  `SpinGap.Pilot.Normalization.empty_energy,
  `SpinGap.Pilot.Normalization.empty_limit,
  `SpinGap.Pilot.Normalization.sum_lines,
  `SpinGap.Pilot.Normalization.energy_apply,
  `SpinGap.Pilot.Normalization.energy_good,
  `SpinGap.Pilot.Normalization.scalar_time,
  `SpinGap.Pilot.Normalization.tensor_time,
  `SpinGap.Pilot.Normalization.vacuum_short,
  `SpinGap.Pilot.Normalization.field_short,
  `SpinGap.Pilot.Normalization.tensor_short,
  `SpinGap.Pilot.Normalization.scalar_vacuum_time,
  `SpinGap.Pilot.Normalization.tensor_vacuum_time,
  `SpinGap.Pilot.Normalization.channel_time,
  `SpinGap.Pilot.Normalization.error_limit,
  `SpinGap.Pilot.Normalization.error_apply,
  `SpinGap.Pilot.Normalization.replace,
  `SpinGap.Pilot.Normalization.check,
  `SpinGap.Pilot.Normalization.charges,
  `SpinGap.Pilot.Normalization.normalized,
  `SpinGap.Pilot.Normalization.basis_charge,
  `SpinGap.Pilot.Normalization.commutator,
  `SpinGap.Pilot.Normalization.scalar_charge,
  `SpinGap.Pilot.Normalization.normalized_any,
  `SpinGap.Pilot.Normalization.translation_law,
  `SpinGap.Pilot.Normalization.ward,
  `SpinGap.Pilot.Normalization.score,
  `SpinGap.Pilot.Normalization.strict_score,
  `SpinGap.Pilot.Normalization.basis_injective,
  `SpinGap.Pilot.Normalization.generator_count,
  `SpinGap.Pilot.Normalization.entries,
  `SpinGap.Pilot.Normalization.saturation,
  `SpinGap.Pilot.Normalization.Theory.free_passes,
  `SpinGap.Pilot.Normalization.Theory.free_support,
  `SpinGap.Pilot.Normalization.allowed_closed,
  `SpinGap.Pilot.Normalization.Theory.silent_iff,
  `SpinGap.Pilot.Normalization.Theory.projection,
  `SpinGap.Pilot.Normalization.Theory.bound,
  `SpinGap.Pilot.Normalization.on_shell,
  `SpinGap.Pilot.Normalization.attained,
  `SpinGap.Pilot.Normalization.support_union,
  `SpinGap.Pilot.Normalization.universal,
  `SpinGap.Pilot.Normalization.universal_words,
  `SpinGap.Pilot.Normalization.energy_bounds,
  `SpinGap.Pilot.Normalization.optimal,
  `SpinGap.Pilot.Normalization.exact_scale,
  `SpinGap.Pilot.Normalization.local_probe,
  `SpinGap.Pilot.Normalization.scalarTest_eq,
  `SpinGap.Pilot.Normalization.sees_point,
  `SpinGap.Pilot.Normalization.sharp_local,
  `SpinGap.Pilot.Normalization.Theory.patch_iff,
  `SpinGap.Pilot.Normalization.universal_patch,
  `SpinGap.Pilot.Normalization.realization]

def weakSteps : List Name := [
  `SpinGap.Pilot.Normalization.response_window,
  `SpinGap.Pilot.Normalization.space_mass,
  `SpinGap.Pilot.Normalization.contracted,
  `SpinGap.Pilot.Normalization.dual_space,
  `SpinGap.Pilot.Normalization.cancel_volume,
  `SpinGap.Pilot.Normalization.sample_limit,
  `SpinGap.Pilot.Normalization.Chart.average_eq,
  `SpinGap.Pilot.Normalization.Chart.average_limit,
  `SpinGap.Pilot.Normalization.Chart.average_majorant,
  `SpinGap.Pilot.Normalization.Chart.limit,
  `SpinGap.Pilot.Normalization.Chart.vertex_limit,
  `SpinGap.Pilot.Normalization.pair_zero,
  `SpinGap.Pilot.Normalization.mixed_value,
  `SpinGap.Pilot.Normalization.out_limit,
  `SpinGap.Pilot.Normalization.in_limit,
  `SpinGap.Pilot.Normalization.mixed_limit,
  `SpinGap.Pilot.Normalization.bracket_energy,
  `SpinGap.Pilot.Locality.bracket_tensor]

def chargeSteps : List Name := [
  `SpinGap.Pilot.Normalization.charge_limit,
  `SpinGap.Pilot.Normalization.energy_apply,
  `SpinGap.Pilot.Normalization.channel_time,
  `SpinGap.Pilot.Normalization.error_limit,
  `SpinGap.Pilot.Normalization.error_apply,
  `SpinGap.Pilot.Normalization.replace,
  `SpinGap.Pilot.Reeh.replace,
  `SpinGap.Pilot.Locality.stress,
  `SpinGap.Pilot.Locality.conditions,
  `SpinGap.Pilot.Locality.locality]

def excluded : List Name := [
  `SpinGap.Pilot.Wightman.FieldsOn.proposition_one_b,
  `SpinGap.Pilot.Wightman.FieldsOn.theorem_one,
  `SpinGap.Theory.operator_gap,
  `SpinGap.Pilot.Reconstruction.Functionals.ward,
  `SpinGap.Pilot.Reconstruction.Functionals.operator_gap,
  `SpinGap.Pilot.Criterion.finite_criterion,
  `SpinGap.Pilot.Normalization.saturation]

def verify (g : Checks) : IO Unit := do
  for n in goals do g.proof n
  for n in weakSteps ++ chargeSteps ++ excluded do
    g.known n
  g.path `SpinGap.Pilot.Normalization.charge_limit weakSteps
    ([`SpinGap.Pilot.Locality.conditions,`SpinGap.Pilot.Normalization.check] ++ excluded)
  g.path `SpinGap.Pilot.Normalization.check (weakSteps ++ chargeSteps) excluded
  g.path `SpinGap.Pilot.Normalization.normalized
    [`SpinGap.Pilot.Normalization.check,`SpinGap.Pilot.Locality.normalization_iff] excluded
  g.path `SpinGap.Pilot.Normalization.realization
    [`SpinGap.Pilot.Normalization.check,`SpinGap.Pilot.Normalization.scalar_charge,
     `SpinGap.Pilot.Normalization.ward,`SpinGap.Pilot.Normalization.score,
     `SpinGap.Pilot.Reconstruction.Functionals.ward,`SpinGap.Pilot.Criterion.finite_criterion,
     `SpinGap.Pilot.Dynamics.edges,`SpinGap.Pilot.Covariance.spectral] []
  g.path `SpinGap.Pilot.Normalization.saturation
    [`SpinGap.Pilot.Normalization.check,`SpinGap.Pilot.Covariance.saturation] []
  g.path `SpinGap.Pilot.Normalization.optimal
    [`SpinGap.Pilot.Normalization.energy_bounds,`SpinGap.Pilot.Normalization.normalized,
     `SpinGap.Pilot.Reconstruction.Functionals.theorem_one,`SpinGap.Pilot.Dynamics.cutoff] []
  g.path `SpinGap.Pilot.Normalization.universal_patch
    [`SpinGap.Pilot.Normalization.universal,`SpinGap.Pilot.Normalization.attained,
     `SpinGap.Pilot.Normalization.normalized,`SpinGap.Pilot.Reconstruction.Functionals.operator_gap,
     `SpinGap.Pilot.Limits.patch_connected] []
  g.path `SpinGap.Pilot.Normalization.sharp_local
    [`SpinGap.Pilot.Normalization.sees_point,`SpinGap.Pilot.Normalization.on_shell,
     `SpinGap.Pilot.Reeh.wave_test] []

end Normalization

def verify (g : Checks) : IO Unit := do
  YmSpinTwo.verify g
  WightmanPilot.verify g
  Multipoint.verify g
  Charge.verify g
  Ward.verify g
  Spectral.verify g
  Reconstruction.verify g
  Cluster.verify g
  Reeh.verify g
  Criterion.verify g
  Limits.verify g
  Shell.verify g
  Fock.verify g
  Dynamics.verify g
  Covariance.verify g
  Causal.verify g
  Locality.verify g
  Normalization.verify g

end LayerChecks
