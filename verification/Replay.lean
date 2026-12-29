import Lean
import Lean.Replay
import LayerChecks
import Forwarding

/-! Replay both libraries and the adapter in a single kernel environment.
With only the adapter modules on the command line, replay them over
their compiled dependencies instead. -/
open Lean PC141Audit

/-- Additional paths from Paper 2. The original application paths remain unchanged. -/
def observationPaths : List (Name × List Name) := [
  (`PC141.Observations.from_spin, [
    `PC141.Observations.cut_equivalence,
    `PC141.Tensor.in_model,
    `PC141.Tensor.operator_gap]),
  (`PC141.Observations.optimal, [
    `PC141.Tensor.Free.saturation]),
  (`PC141.Observations.OneRow.determination, [
    `PC141.Observations.OneRow.shear_formula,
    `PC141.Observations.OneRow.exchange_pulses,
    `PC141.Observations.OneRow.test_limit]),
  (`PC141.Observations.LocalLaw.value_iff, [
    `PC141.Observations.LocalLaw.Spot.equations,
    `PC141.Observations.LocalLaw.Spot.charge]),
  (`PC141.Observations.Ward.sparse_axis_iff, [
    `PC141.Observations.Ward.axis_iff]),
  (`PC141.Observations.Joint.compare, [
    `PC141.Observations.OneRow.determination,
    `PC141.Observations.Joint.excited_iff,
    `PC141.Tensor.exact_spectrum]),
  (`PC141.Observations.Joint.reject, [
    `PC141.Observations.Joint.approx_iff]),
  (`PC141.Observations.SingleWindow.expose, [
    `PC141.Observations.SingleWindow.linear_iff,
    `PC141.Observations.SingleWindow.score_iff,
    `PC141.Observations.LocalLaw.value_iff,
    `PC141.Observations.OneRow.shear_formula]),
  (`PC141.Observations.SingleWindow.liminf, [
    `PC141.Observations.SingleWindow.linear_limit,
    `PC141.Observations.SingleWindow.positive]),
  (`PC141.Observations.SingleWindow.growing, [
    `PC141.Observations.SingleWindow.transfer,
    `TensorWightman.QFT.ShapeLimits.reconstruction]),
  (`PC141.Observations.Examples.selection_without_floor, [
    `PC141.Observations.Stability.selected,
    `PC141.Observations.Examples.no_floor,
    `TensorWightman.QFT.FixedTails.ultra]),
  (`PC141.Observations.MassMatching.matching, [
    `PC141.Observations.MassMatching.heavy_lists])]

def endpoints : List Name := [
  `PC141.Tensor.conditions,
  `PC141.Tensor.original_value,
  `PC141.Tensor.boost,
  `PC141.Tensor.exchange,
  `PC141.Tensor.divergence,
  `PC141.Tensor.charge,
  `PC141.Tensor.threshold_iff,
  `PC141.Tensor.word_gap,
  `PC141.Tensor.gap,
  `PC141.Tensor.all_models,
  `PC141.Tensor.positive_iff,
  `PC141.Tensor.edges,
  `PC141.Tensor.hamiltonian_gap,
  `PC141.Tensor.translations,
  `PC141.Tensor.same_generator,
  `PC141.Tensor.operator_gap,
  `PC141.Tensor.exact_spectrum,
  `PC141.Tensor.from_distributions,
  `PC141.Tensor.same_gap,
  `PC141.Tensor.local_gap,
  `PC141.Tensor.gram_gap,
  `PC141.Tensor.reflected_bound,
  `PC141.Tensor.gram_edge,
  `PC141.Tensor.symmetry_test,
  `PC141.Tensor.divergence_test,
  `PC141.Tensor.ward_test,
  `PC141.Tensor.low_orders_iff,
  `PC141.Tensor.LowOrders.transfer,
  `PC141.Tensor.probe_transfer,
  `PC141.Tensor.low_gap,
  `PC141.Tensor.fields_gap,
  `PC141.Tensor.fourth_order_gap,
  `PC141.Tensor.fourth_order_local,
  `PC141.Tensor.degree_two_gap,
  `PC141.Tensor.degree_two_fields,
  `PC141.Tensor.excited_transfer,
  `PC141.Tensor.compare_edges,
  `PC141.Tensor.half_bound,
  `PC141.Tensor.degree_two_compare,
  `PC141.Tensor.Approximants.uniform,
  `PC141.Tensor.Approximants.weak,
  `PC141.Tensor.Approximants.compactness,
  `PC141.Tensor.Approximants.nontrivial,
  `PC141.Tensor.Approximants.of_local,
  `PC141.Tensor.Approximants.of_euclidean,
  `PC141.Tensor.limiting_charge,
  `PC141.Tensor.Approximants.equations,
  `PC141.Tensor.spin_read,
  `PC141.Tensor.threshold_closed_through,
  `PC141.Tensor.threshold_closed,
  `PC141.Tensor.Approximants.stress,
  `PC141.Tensor.Approximants.normalized]

def limitTheorems : List Name := [
  `PC141.Tensor.Scalar.norm_value,
  `PC141.Tensor.Scalar.spin_value,
  `PC141.Tensor.Scalar.window_fits,
  `PC141.Tensor.Scalar.law_iff,
  `PC141.Tensor.Scalar.trials_iff,
  `PC141.Tensor.Scalar.Trials.reconstruct,
  `PC141.Tensor.Scalar.rational_criterion,
  `PC141.Tensor.Scalar.excited_iff,
  `PC141.Tensor.Scalar.Trials.transfer,
  `PC141.Tensor.Scalar.balanced,
  `PC141.Tensor.Scalar.analytic,
  `PC141.Tensor.LowOrders.fixed,
  `PC141.Tensor.fixed_normalization,
  `PC141.Tensor.Certified.gap,
  `PC141.Tensor.Certified.charge,
  `PC141.Tensor.Approximants.closed,
  `PC141.Tensor.Approximants.certified_subsequence,
  `PC141.Tensor.Approximants.certified_nontrivial,
  `PC141.Tensor.Approximants.certified_limit,
  `PC141.Tensor.Approximants.certified_local,
  `PC141.Tensor.Approximants.certified_euclidean,
  `PC141.Tensor.Certified.lower,
  `PC141.Tensor.Certified.transfer,
  `PC141.Tensor.Certified.often,
  `PC141.Tensor.InteriorCutsAt.select,
  `PC141.Tensor.InteriorCutsAt.certify,
  `PC141.Tensor.InteriorCuts.of_thresholds,
  `PC141.Tensor.InteriorCuts.limit,
  `PC141.Tensor.InteriorCuts.product,
  `PC141.Tensor.InteriorCuts.diagonal,
  `PC141.Tensor.InteriorCuts.compactness,
  `PC141.Tensor.InteriorCuts.nontrivial,
  `PC141.Tensor.InteriorCuts.finite_reflected,
  `PC141.Tensor.InteriorCuts.reflected,
  `PC141.Tensor.InteriorCuts.reflected_gap,
  `PC141.Tensor.Approximants.interior,
  `PC141.Tensor.Approximants.fourth_completion,
  `PC141.Tensor.Certified.closed_through,
  `PC141.Tensor.Certified.closed,
  `PC141.Tensor.InteriorCutsAt.cluster_point,
  `PC141.Tensor.InteriorCutsAt.certify_entries,
  `PC141.Tensor.InteriorCutsAt.completion,
  `PC141.Tensor.InteriorCuts.fourth_completion,
  `PC141.Tensor.InteriorCuts.balanced_completion,
  `PC141.Tensor.InteriorCuts.finite_gap,
  `PC141.Tensor.certified_of_experiments,
  `PC141.Tensor.FiniteCuts.certify,
  `PC141.Tensor.finite_cuts_iff,
  `PC141.Tensor.FiniteCuts.gap,
  `PC141.Tensor.finite_obstruction,
  `PC141.Tensor.InteriorCutsAt.certify_analytic,
  `PC141.Tensor.InteriorCutsAt.analytic_gap]

def freeTheorems : List Name := [
  `PC141.Tensor.Free.transformation,
  `PC141.Tensor.Free.axioms,
  `PC141.Tensor.Free.evaluate,
  `PC141.Tensor.Free.equations,
  `PC141.Tensor.Free.charge,
  `PC141.Tensor.Free.edge,
  `PC141.Tensor.Free.support,
  `PC141.Tensor.Free.excited,
  `PC141.Tensor.Free.joint_spectrum,
  `PC141.Tensor.Free.energy,
  `PC141.Tensor.Free.sharp,
  `PC141.Tensor.Free.saturation,
  `PC141.Tensor.Free.gram_saturation,
  `PC141.Tensor.Free.low,
  `PC141.Tensor.Free.low_excited,
  `PC141.Tensor.Free.scalar_coefficient,
  `PC141.Tensor.Free.energy_ceiling,
  `PC141.Tensor.Free.low_saturation,
  `PC141.Tensor.Free.degree_two_saturation]

def probeTheorems : List Name := [
  `PC141.Tensor.StressPair.products,
  `PC141.Tensor.StressPair.pair_limit,
  `PC141.Tensor.StressPair.spin_limit,
  `PC141.Tensor.StressPair.threshold_limit,
  `PC141.Tensor.StressPair.Approachable.threshold,
  `PC141.Tensor.StressPair.threshold_iff,
  `PC141.Tensor.StressPair.separate,
  `PC141.Tensor.StressPair.robust_separation,
  `PC141.Tensor.StressPair.transfer,
  `PC141.Tensor.StressPair.gap_of_experiments,
  `PC141.Tensor.StressPair.exact_data,
  `PC141.Tensor.StressPair.trials_iff,
  `PC141.Tensor.StressPair.gap_of_trials,
  `PC141.Tensor.StressPair.rational_iff,
  `PC141.Tensor.Free.stress_trials,
  `PC141.Tensor.Free.stress_rational,
  `PC141.Tensor.Free.stress_approximation,
  `PC141.Tensor.Free.stress_separation,
  `PC141.Tensor.Free.stress_infeasible,
  `PC141.Tensor.Free.balanced_saturation]

def rowTheorems : List Name := [
  `PC141.Tensor.StressRows.anchors_exist,
  `PC141.Tensor.StressRows.row_limit,
  `PC141.Tensor.StressRows.conjugate,
  `PC141.Tensor.StressRows.full_limit,
  `PC141.Tensor.StressRows.threshold,
  `PC141.Tensor.StressRows.transfer,
  `PC141.Tensor.StressRows.RowApprox.threshold,
  `PC141.Tensor.StressRows.threshold_iff,
  `PC141.Tensor.StressRows.separate,
  `PC141.Tensor.StressRows.robust_separation,
  `PC141.Tensor.StressRows.row_data,
  `PC141.Tensor.StressRows.trials_iff,
  `PC141.Tensor.StressRows.gap_of_trials,
  `PC141.Tensor.StressRows.rational_iff,
  `PC141.Tensor.StressRows.fixed_certificate,
  `PC141.Tensor.Free.row_trials,
  `PC141.Tensor.Free.row_rational,
  `PC141.Tensor.Free.row_approximation,
  `PC141.Tensor.Free.row_separation,
  `PC141.Tensor.Free.fixed_saturation]

/-- An ordinary import exposes only a module's interface. Replay needs the
original declarations with their proof bodies, including private auxiliaries. -/
def readProject (m : Name) : IO ModuleData := do
  let f ← findOLean m
  let parts ← readModuleDataParts #[f, OLeanLevel.server.adjustFileName f,
    OLeanLevel.private.adjustFileName f]
  let some (data, _) := parts[2]? | throw <| IO.userError s!"Missing private object for {m}"
  unless parts.size == 3 && data.isModule do
    throw <| IO.userError s!"Incomplete module data for {m}"
  return data

structure Dependencies where
  visited : Std.HashSet Name := {}
  axioms : Std.HashSet Name := {}

/-- Traverse every type and value in the full dependency closure. -/
def dependencies (env : Kernel.Environment) (roots : Array Name) : IO Dependencies := do
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while let some n := pending.back? do
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throw <| IO.userError s!"Missing dependency {n}"
    if ci matches .axiomInfo _ then axioms := axioms.insert n
    for dep in ci.getUsedConstantsAsSet do
      unless seen.contains dep do pending := pending.push dep
  return ⟨seen, axioms⟩

/-- Direct dependencies of each safe declaration, read back from the replayed
kernel. In a complete run no initial declaration can refer to a fresh name.
Retain direct external references but stop the path walk at the imports. -/
abbrev ProjectGraph := Std.HashMap Name (Array Name)

def projectGraph (kernel : Kernel.Environment) (roots : Array Name) : IO ProjectGraph := do
  let mut graph : ProjectGraph := {}
  for n in roots do
    let some ci := kernel.find? n | throw <| IO.userError s!"Missing after replay {n}"
    graph := graph.insert n ci.getUsedConstantsAsSet.toList.toArray
  return graph

def projectPaths (graph : ProjectGraph) (target : Name) : Std.HashSet Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut pending := #[target]
  while let some n := pending.back? do
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some edges := graph[n]? | continue
    for dep in edges do
      unless seen.contains dep do pending := pending.push dep
  return seen

structure AuditContext where
  kernel : Kernel.Environment
  graph : Option ProjectGraph

def audit (env : AuditContext) (target : Name) (required : List Name)
    (excluded : List Name := []) : IO Unit := do
  let seen ← match env.graph with
    | some graph => pure (projectPaths graph target)
    | none => do pure (← dependencies env.kernel #[target]).visited
  for n in required do
    unless seen.contains n do throw <| IO.userError s!"Missing dependency {n} of {target}"
  for n in excluded do
    if seen.contains n then throw <| IO.userError s!"Unexpected dependency {n} of {target}"

/-- Keeping each group in a fresh Lean task isolates its heartbeat budget.
Every group extends the same kernel environment. No imported project object
is used to seed that environment in a full run. -/
def replayParts (env : Kernel.Environment) (parts : Array (Std.HashMap Name ConstantInfo)) :
    IO Kernel.Environment := do
  let mut current := env
  for part in parts do
    if part.isEmpty then continue
    let task ← IO.asTask (current.replay part) .dedicated
    current ← IO.ofExcept task.get
    IO.println s!"Replayed {part.size} safe declarations"
  return current

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mods := args.map String.toName
  let client := fun m : Name => m.toString.startsWith "PC141" || m == `StressRows
  let quick := mods.all client
  unless mods.contains `PC141Tensor && mods.eraseDups.length == mods.length &&
      (quick || (mods.contains `TensorWightman && mods.contains `ReconCanonical &&
         mods.contains `Theorem1 && mods.contains `LawEdges)) do
    throw <| IO.userError "Missing root module or repeated project module"
  let mut deps : Array Import := #[]
  let mut fresh : Std.HashMap Name ConstantInfo := {}
  let mut parts : Array (Std.HashMap Name ConstantInfo) := #[]
  let mut batch : Std.HashMap Name ConstantInfo := {}
  let mut skipped : Array Name := #[]
  let mut proofs := 0
  for m in mods do
    if (m.getRoot != `TensorWightman && batch.size >= 2500) ||
        m == `TensorWightman || m == `PC141Words then
      parts := parts.push batch
      batch := {}
    let data ← readProject m
    for d in data.imports do
      unless mods.contains d.module do
        unless d.module.getRoot == `Mathlib || d.module.getRoot == `Init ||
            (quick && !client d.module) do
          throw <| IO.userError s!"Unexpected dependency {d.module} of {m}"
        unless deps.any (·.module == d.module) do deps := deps.push d
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        skipped := skipped.push ci.name
        continue
      if ci matches .axiomInfo _ then throw <| IO.userError s!"Project axiom {ci.name}"
      if ci.getUsedConstantsAsSet.contains `sorryAx then
        throw <| IO.userError s!"Unfinished declaration {ci.name}"
      if let some prior := fresh[ci.name]? then
        -- Compare complete declarations, including opaque theorem bodies.
        unless prior == ci do
          throw <| IO.userError s!"Conflicting definitions of {ci.name}"
        continue
      fresh := fresh.insert ci.name ci
      batch := batch.insert ci.name ci
      if ci matches .thmInfo _ then proofs := proofs + 1
  let hasFree := mods.contains `PC141Free
  let hasLimits := mods.contains `PC141Experiments
  let targets := endpoints ++ (if hasFree then freeTheorems else []) ++
    (if hasLimits then limitTheorems else []) ++
    (if mods.contains `PC141SharpTrials then probeTheorems else []) ++
    (if mods.contains `StressRows then rowTheorems else [])
  for n in targets do
    unless fresh.contains n do throw <| IO.userError s!"Missing endpoint {n}"
    unless fresh[n]! matches .thmInfo _ do throw <| IO.userError s!"Not a theorem {n}"
  IO.println s!"Project modules including the root {mods.length}"
  IO.println s!"Safe declarations {fresh.size}, theorem declarations {proofs}"
  let base := (← importModules deps {} 0 (level := .private)).toKernelEnv
  let mut replay := parts.push batch
  for (n,ci) in fresh.toList do
    if let some existing := base.find? n then
      -- Imported equation lemmas may be generated in both of the independent
      -- branches. A full replay always starts with no project constants.
      unless quick && n.getRoot == `SpinGap && (ci matches .thmInfo _) &&
          ci == existing do
        throw <| IO.userError s!"Already in the initial environment {n}"
      IO.println s!"Shared equation theorem checked for identity {n}"
      replay := replay.map fun part => part.erase n
  let kernel ← replayParts base replay
  let u ← dependencies kernel fresh.keys.toArray
  let graph ← projectGraph kernel fresh.keys.toArray
  let checked : AuditContext := ⟨kernel, if quick then none else some graph⟩
  for n in skipped do
    if u.visited.contains n then throw <| IO.userError s!"Unsafe or partial dependency {n}"
  let allowed := [`propext,`Classical.choice,`Quot.sound]
  for n in u.axioms do
    unless allowed.contains n do throw <| IO.userError s!"Unexpected axiom {n}"
  IO.println s!"Axioms in the full closure {allowed.filter (u.axioms.contains ·)}"
  IO.println s!"Excluded unsafe or partial declarations {skipped.size}, none used by safe declarations"
  audit checked `PC141.Tensor.from_distributions [
    `TensorWightman.QFT.ComponentData.reconstruction,
    `TensorWightman.QFT.ComponentData.Data.word_iff,
    `TensorWightman.QFT.ComponentData.expand_spectators,
    `TensorWightman.QFT.Last.Data.energy_gap_iff,
    `PC141.Tensor.conditions, `PC141.Tensor.boost, `PC141.Tensor.charge,
    `PC141.Tensor.probe_eq, `PC141.Tensor.translations, `PC141.Tensor.all_models,
    `SpinGap.Pilot.Reconstruction.Functionals.theorem_one,
    `SpinGap.Pilot.Reconstruction.Cyclic.theorem_one,
    `SpinGap.Pilot.Wightman.FieldsOn.proposition_one_b_vacuum,
    `SpinGap.Pilot.Wightman.FieldsOn.theorem_one_scalar]
  audit checked `PC141.Tensor.exact_spectrum [
    `PC141.Tensor.generator, `PC141.Tensor.bounds_eq,
    `SpinGap.Pilot.Reconstruction.Cyclic.inequality_two,
    `SpinGap.Pilot.Wightman.FieldsOn.inequality_two_scalar]
  audit checked `PC141.Tensor.same_gap [
    `TensorWightman.QFT.ComponentData.WightmanAxioms.samples_iff,
    `TensorWightman.QFT.JointVacuum.joint_boundary, `PC141.Tensor.in_model]
  audit checked `PC141.Tensor.reflected_bound [
    `PC141.Tensor.in_model, `TensorWightman.QFT.Last.Data.heat_gap_iff,
    `TensorWightman.QFT.ComponentData.WightmanAxioms.sampled_graph,
    `TensorWightman.QFT.Last.Data.heat_generator,
    `TensorWightman.QFT.Reconstruction.matrix_countable]
  audit checked `PC141.Tensor.gram_edge [
    `PC141.Tensor.edges, `TensorWightman.QFT.ComponentData.WightmanAxioms.local_gram_iff]
  audit checked `PC141.Tensor.degree_two_fields [
    `PC141.Tensor.low_orders_iff, `PC141.Tensor.probe_transfer,
    `PC141.Tensor.in_model, `TensorWightman.QFT.ComponentData.WightmanAxioms.gram_through_iff,
    `TensorWightman.QFT.Wightman.System.point_compare,
    `TensorWightman.QFT.OperatorTheory.System.region_separating,
    `TensorWightman.QFT.Reeh.Spectrum.sampled_total]
  audit checked `PC141.Tensor.degree_two_compare [
    `PC141.Tensor.compare_edges, `PC141.Tensor.exact_spectrum,
    `TensorWightman.QFT.ComponentData.SameThrough.excitation,
    `TensorWightman.QFT.Last.Data.mass_gap_iff]
  audit checked `PC141.Tensor.Approximants.nontrivial [
    `PC141.Tensor.low_gap, `TensorWightman.QFT.ComponentData.gapped_nontrivial,
    `TensorWightman.QFT.ComponentData.WeakLimit.mass_bound,
    `TensorWightman.QFT.Lists.tensor_bound, `TensorWightman.QFT.Cluster.WordSystem.diagonal_limit]
  audit checked `PC141.Tensor.Approximants.normalized [
    `PC141.Tensor.limiting_charge, `PC141.Tensor.threshold_closed,
    `TensorWightman.QFT.ComponentData.cutoff_eval, `PC141.Tensor.in_model]
  if hasLimits then
    audit checked `PC141.Tensor.Scalar.rational_criterion [
      `PC141.Tensor.Scalar.Trials.reconstruct,
      `PC141.Tensor.Scalar.trials_iff,
      `PC141.Tensor.Scalar.law_iff,
      `PC141.Tensor.Scalar.norm_value,
      `PC141.Tensor.Scalar.spin_value,
      `PC141.Tensor.LowOrders.fixed,
      `PC141.Tensor.spin_read,
      `TensorWightman.QFT.ComponentData.FiniteTests.rational_reduction,
      `TensorWightman.QFT.ComponentData.FiniteTests.countable_reduction,
      `TensorWightman.QFT.ComponentData.FiniteTests.Coherent.extend,
      `TensorWightman.QFT.ComponentData.FiniteTests.clusters_iff,
      `TensorWightman.QFT.Constraints.rational_iff,
      `TensorWightman.QFT.OperatorTheory.packet_reconstruction,
      `PC141.Tensor.low_gap] [
      `TensorWightman.QFT.ComponentData.FiniteTests.gapped_checks,
      `TensorWightman.QFT.ComponentData.FiniteTests.gapped_existence,
      `PC141.Tensor.Certified.closed_through,
      `PC141.Tensor.FiniteCuts.certify,
      `PC141.Tensor.InteriorCutsAt.cluster_point]
    audit checked `PC141.Tensor.Scalar.balanced [
      `PC141.Tensor.Scalar.Trials.reconstruct,
      `PC141.Tensor.Scalar.Trials.transfer,
      `TensorWightman.QFT.ComponentData.FiniteTests.determine,
      `TensorWightman.QFT.JointVacuum.reflected_injective,
      `PC141.Tensor.LowOrders.transfer,
      `PC141.Tensor.probe_transfer,
      `PC141.Tensor.low_gap]
    audit checked `PC141.Tensor.Scalar.analytic [
      `TensorWightman.QFT.ComponentData.FiniteTests.continuation,
      `TensorWightman.QFT.AnalyticData.of_wightman,
      `TensorWightman.QFT.Forward.windows_unique,
      `PC141.Tensor.low_gap]
    audit checked `PC141.Tensor.finite_obstruction [
      `PC141.Tensor.FiniteCuts.gap,
      `PC141.Tensor.certified_of_experiments,
      `TensorWightman.QFT.ComponentData.FiniteAdherence.net,
      `TensorWightman.QFT.ComponentData.EntryLimit.spectral,
      `PC141.Tensor.Certified.closed_through,
      `PC141.Tensor.low_gap] [
      `TensorWightman.QFT.ComponentData.DiagonalBounds,
      `TensorWightman.QFT.ComponentData.ProductBounds,
      `PC141.Tensor.InteriorCutsAt.cluster_point]
    audit checked `PC141.Tensor.InteriorCutsAt.analytic_gap [
      `PC141.Tensor.InteriorCutsAt.certify_analytic,
      `TensorWightman.QFT.AnalyticData.Axioms.reconstruction,
      `TensorWightman.QFT.AnalyticData.SampleLimit.weak,
      `TensorWightman.QFT.AnalyticData.SampleLimits.weak,
      `TensorWightman.QFT.Forward.windows_unique,
      `PC141.Tensor.Certified.closed_through,
      `PC141.Tensor.low_gap] [
      `TensorWightman.QFT.ComponentData.DiagonalBounds,
      `TensorWightman.QFT.ComponentData.ProductBounds,
      `PC141.Tensor.InteriorCutsAt.cluster_point]
    audit checked `PC141.Tensor.InteriorCuts.finite_gap [
      `PC141.Tensor.threshold_closed_through,
      `PC141.Tensor.Certified.closed_through,
      `TensorWightman.QFT.JointVacuum.reflected_limit,
      `TensorWightman.QFT.ComponentData.Data.pair_bound,
      `PC141.Tensor.low_gap,
      `PC141.Tensor.LowOrders.fixed,
      `SpinGap.Pilot.Limits.endpoint,
      `TensorWightman.QFT.ComponentData.EntryLimit.weak_through,
      `TensorWightman.QFT.ComponentData.WightmanAxioms.gram_laplace] [
      `TensorWightman.QFT.ComponentData.MassBound,
      `TensorWightman.QFT.ComponentData.DiagonalBounds,
      `TensorWightman.QFT.ComponentData.ProductBounds,
      `PC141.Tensor.InteriorCutsAt.cluster_point]
    audit checked `PC141.Tensor.InteriorCuts.balanced_completion [
      `PC141.Tensor.InteriorCutsAt.cluster_point,
      `PC141.Tensor.Certified.closed,
      `TensorWightman.QFT.ComponentData.ProductBounds.ultralimit,
      `TensorWightman.QFT.ComponentData.balanced_covers,
      `TensorWightman.QFT.ComponentData.Kinematics.determine_cut,
      `PC141.Tensor.InteriorCutsAt.completion,
      `TensorWightman.QFT.JointVacuum.reflected_injective]
  if hasFree then
    audit checked `PC141.Tensor.Free.degree_two_saturation [
      `PC141.Tensor.Free.energy_ceiling, `PC141.Tensor.Free.low_excited,
      `PC141.Tensor.low_gap, `PC141.Tensor.exact_spectrum,
      `TensorWightman.QFT.ComponentData.WightmanAxioms.gram_through_iff,
      `SpinGap.Pilot.Fock.scalar_form, `SpinGap.Pilot.Shell.energy_cut]
    audit checked `PC141.Tensor.Free.gram_saturation [
      `PC141.Tensor.Free.energy, `TensorWightman.QFT.ComponentData.WightmanAxioms.countable_gap_iff,
      `TensorWightman.QFT.Last.Data.heat_core, `TensorWightman.QFT.Last.Data.heat_gap_iff]
    audit checked `PC141.Tensor.Free.saturation [
      `PC141.Tensor.from_distributions, `PC141.Tensor.exact_spectrum,
      `PC141.Tensor.Free.transformation, `PC141.Tensor.Free.equations,
      `PC141.Tensor.Free.charge, `PC141.Tensor.Free.excited, `PC141.Tensor.Free.edge,
      `PC141.Tensor.Free.joint_spectrum, `PC141.Tensor.Free.energy,
      `TensorWightman.QFT.TensorLabels.Multiplet.tests_iff,
      `TensorWightman.QFT.TensorLabels.Multiplet.axioms,
      `SpinGap.Pilot.Locality.conditions, `SpinGap.Pilot.Normalization.scalar_charge,
      `SpinGap.Pilot.Dynamics.joint, `SpinGap.Pilot.Dynamics.edges,
      `SpinGap.Pilot.Dynamics.continuum]
  if hasLimits then
    audit checked `PC141.Tensor.Approximants.closed [
      `PC141.Tensor.LowOrders.fixed,
      `SpinGap.Pilot.Reeh.fixed_action,
      `PC141.Tensor.Approximants.normalized,
      `PC141.Tensor.threshold_closed]
    audit checked `PC141.Tensor.Approximants.fourth_completion [
      `PC141.Tensor.InteriorCutsAt.cluster_point,
      `PC141.Tensor.Certified.closed,
      `TensorWightman.QFT.ComponentData.EntryLimit.weak,
      `TensorWightman.QFT.ComponentData.ProductBounds.ultralimit,
      `TensorWightman.QFT.ComponentData.WightmanAxioms.gram_laplace,
      `PC141.Tensor.probe_transfer] [
      `TensorWightman.QFT.ComponentData.gram_convergence_iff,
      `TensorWightman.QFT.ComponentData.ProductBounds.compactness]
  if mods.contains `PC141SharpTrials then
    audit checked `PC141.Tensor.Free.stress_separation [
      `PC141.Tensor.Free.edge,
      `SpinGap.Pilot.Dynamics.edges,
      `PC141.Tensor.StressPair.robust_separation,
      `PC141.Tensor.StressPair.Approachable.threshold,
      `PC141.Tensor.StressPair.threshold_limit,
      `PC141.Tensor.StressPair.spin_limit,
      `PC141.Tensor.StressPair.pair_limit,
      `PC141.Tensor.StressPair.products,
      `PC141.Tensor.spin_read,
      `TensorWightman.QFT.ComponentData.PositiveOn.pair,
      `TensorWightman.QFT.JointVacuum.reflected_limit,
      `TensorWightman.QFT.JointVacuum.reflected_injective] [
      `PC141.Tensor.low_gap,
      `PC141.Tensor.Certified.closed_through,
      `PC141.Tensor.finite_obstruction,
      `TensorWightman.QFT.ComponentData.DiagonalBounds]
    audit checked `PC141.Tensor.Free.stress_rational [
      `PC141.Tensor.Free.edge,
      `PC141.Tensor.StressPair.trials_iff,
      `PC141.Tensor.StressPair.transfer,
      `PC141.Tensor.Scalar.trials_iff,
      `TensorWightman.QFT.ComponentData.FiniteTests.rational_reduction,
      `TensorWightman.QFT.ComponentData.FiniteTests.countable_reduction,
      `TensorWightman.QFT.Constraints.rational_iff] [
      `TensorWightman.QFT.ComponentData.FiniteTests.gapped_checks,
      `PC141.Tensor.low_gap]
    audit checked `PC141.Tensor.Free.balanced_saturation [
      `PC141.Tensor.Free.low_saturation,
      `PC141.Tensor.Free.energy_ceiling,
      `PC141.Tensor.Free.low_excited,
      `TensorWightman.QFT.ComponentData.FiniteTests.determine,
      `TensorWightman.QFT.JointVacuum.reflected_injective]
  if mods.contains `StressRows then
    audit checked `PC141.Tensor.Free.row_separation [
      `PC141.Tensor.Free.edge,
      `PC141.Tensor.StressRows.robust_separation,
      `PC141.Tensor.StressRows.threshold,
      `PC141.Tensor.StressRows.full_limit,
      `PC141.Tensor.StressRows.conjugate,
      `PC141.Tensor.StressRows.row_limit,
      `PC141.Tensor.StressPair.products,
      `PC141.Tensor.StressPair.threshold_limit,
      `TensorWightman.QFT.JointVacuum.pinned_injective] [
      `PC141.Tensor.low_gap,
      `PC141.Tensor.Free.stress_separation,
      `PC141.Tensor.StressPair.robust_separation,
      `TensorWightman.QFT.ComponentData.DiagonalBounds]
    audit checked `PC141.Tensor.Free.row_rational [
      `PC141.Tensor.StressRows.trials_iff,
      `PC141.Tensor.StressRows.transfer,
      `TensorWightman.QFT.ComponentData.FiniteTests.rational_reduction,
      `TensorWightman.QFT.JointVacuum.pinned_limit] [
      `PC141.Tensor.low_gap,
      `TensorWightman.QFT.ComponentData.FiniteTests.gapped_checks]
    audit checked `PC141.Tensor.Free.fixed_saturation [
      `PC141.Tensor.Free.low_saturation,
      `PC141.Tensor.Free.low_excited,
      `TensorWightman.QFT.ComponentData.fixed_determine,
      `TensorWightman.QFT.JointVacuum.pinned_injective]
  unless quick do
    -- The common evolution is proved before specializing to the physical
    -- stress tensor. Check both spectral formulas and the stress-free path.
    audit checked `SpinGap.Pilot.Wightman.System.heatOp_eq_heat [
      `SpinGap.Pilot.PVM.Family.eval, `TensorWightman.QFT.Last.Data.heat_eval] [
      `SpinGap.Pilot.Wightman.StressTensor, `SpinGap.Pilot.StressInput, `SpinGap.Pilot.StressInput.R]
    audit checked `SpinGap.Pilot.Wightman.System.physical_heat [
      `SpinGap.Pilot.Wightman.System.heatOp_eq_heat, `SpinGap.Pilot.StressInput.R]
    audit checked `SpinGap.Pilot.Wightman.System.shift [
      `SpinGap.Pilot.Wightman.System.heatOp_eq_heat, `TensorWightman.QFT.Wightman.System.shift]
    audit checked `SpinGap.Pilot.Wightman.Multiplet.heat_vacuum [
      `SpinGap.Pilot.Wightman.System.physical_heat, `TensorWightman.QFT.Last.Data.heat_vacuum]
    for key in ["state_shift", "strict_shift", "os_shift", "os_time"] do
      audit checked (.str `SpinGap.Pilot.Wightman.Multiplet key) [
        `SpinGap.Pilot.Wightman.System.physical_heat, .str `TensorWightman.QFT.Wightman.Multiplet key]
    audit checked `SpinGap.Pilot.Wightman.Multiplet.os_space [
      `TensorWightman.QFT.Wightman.Multiplet.os_space]
    IO.println "Heat and translation paths 9"
    -- The full and finite-order witnesses share one variance calculation.
    for target in [`PC141.Tensor.Free.excited, `PC141.Tensor.Free.low_excited] do
      audit checked target [`PC141.Tensor.Free.scalar_variance,
        `PC141.Tensor.Free.scalar_matrix, `SpinGap.Pilot.Fock.variance]
    audit checked `PC141.Tensor.Free.scalar_coefficient [`PC141.Tensor.Free.scalar_matrix]
    IO.println "Free scalar witness paths 3"
    -- Check the specializations and the mass and energy windows in every model.
    audit checked `PC141.Tensor.bounds_eq [
      `TensorWightman.QFT.Last.energy_open]
    audit checked `PC141.Tensor.energyWindow [
      `TensorWightman.QFT.Last.energyBand]
    audit checked `PC141.Tensor.massWindow [
      `TensorWightman.QFT.Last.massBand]
    audit checked `PC141.Tensor.energy_open [
      `TensorWightman.QFT.Last.energy_open]
    audit checked `PC141.Tensor.mass_open [
      `TensorWightman.QFT.Last.mass_open]
    audit checked `SpinGap.Pilot.PVM.Family.scale [
      `TensorWightman.QFT.PVM.Family.psi_smul]
    audit checked `SpinGap.Pilot.Corr.δ_limit [
      `TensorWightman.QFT.ChargeBoundary.centered_limit]
    audit checked `PC141.Tensor.all_models [
      `TensorWightman.QFT.Last.energy_open, `TensorWightman.QFT.Last.mass_open]
    IO.println "Application specializations 8 paths"
    -- The same bases and Lorentz transformations serve the word criterion,
    -- the physical boost formula and the general free-field component law.
    audit checked `SpinGap.Flux.axis_coord [
      `SpinGap.Flux.axis, `SpinGap.Flux.coord, `TensorWightman.QFT.coords,
      `TensorWightman.QFT.Null.U]
    audit checked `SpinGap.Pilot.Null.unit_eq [
      `SpinGap.Pilot.Null.U_entry, `SpinGap.Flux.axis_coord,
      `TensorWightman.QFT.TensorLabels.unit]
    audit checked `SpinGap.Pilot.Null.vector_entry [
      `SpinGap.Pilot.Null.unit_eq, `TensorWightman.QFT.TensorLabels.apply_unit,
      `TensorWightman.QFT.TensorLabels.column, `TensorWightman.QFT.TensorLabels.realVec]
    audit checked `PC141.Tensor.boost [
      `SpinGap.Pilot.Null.vector_entry, `TensorWightman.QFT.Reconstruction.Frame.linear_boost,
      `SpinGap.Pilot.Null.bij]
    audit checked `SpinGap.Pilot.Null.vector_flow [
      `SpinGap.Pilot.Full.vector, `TensorWightman.QFT.TensorLabels.boost_real]
    audit checked `SpinGap.Pilot.Null.pair_flow [
      `SpinGap.Pilot.Full.pair_real, `TensorWightman.QFT.TensorLabels.boost_real]
    audit checked `SpinGap.Pilot.Null.t_U [
      `SpinGap.Pilot.Covariance.blend, `SpinGap.Pilot.Covariance.blend_axes]
    audit checked `SpinGap.Pilot.Covariance.expand_four [
      `SpinGap.Pilot.Null.unit_eq, `TensorWightman.QFT.TensorLabels.expand_real]
    audit checked `SpinGap.Pilot.Covariance.component_action [
      `SpinGap.Pilot.Null.vector_entry, `SpinGap.Pilot.Covariance.transform_scalar,
      `SpinGap.Pilot.Covariance.transform_tensor, `SpinGap.Pilot.Covariance.complex_blend]
    audit checked `SpinGap.Pilot.Covariance.component_boost [
      `SpinGap.Pilot.Covariance.component_action, `TensorWightman.QFT.TensorLabels.vector_boost]
    audit checked `PC141.Tensor.Free.transformation [
      `SpinGap.Pilot.Covariance.component_action, `SpinGap.Pilot.Null.vector_entry]
    audit checked `SpinGap.Pilot.Covariance.boost_tensor [
      `SpinGap.Pilot.Covariance.linear_boost,
      `TensorWightman.QFT.Reconstruction.Frame.linear_boost]
    audit checked `SpinGap.Pilot.Covariance.response_frame [
      `SpinGap.Pilot.Covariance.event_orthogonal, `TensorWightman.QFT.Last.dual_inner,
      `TensorWightman.QFT.Last.dualAction]
    audit checked `SpinGap.Pilot.Covariance.dual_point [
      `SpinGap.Pilot.Covariance.dual_mom, `TensorWightman.QFT.Last.dual_momentum]
    audit checked `SpinGap.Pilot.Shell.response_smear [
      `SpinGap.Pilot.Shell.turn, `TensorWightman.QFT.JointVacuum.orderedIsometry]
    audit checked `SpinGap.Pilot.Curl.wick [
      `SpinGap.Pilot.Tensor.wick_entry, `SpinGap.Pilot.Tensor.wickFactor,
      `SpinGap.Pilot.Stress.ordered]
    audit checked `SpinGap.Pilot.Multi.arg_eq [
      `SpinGap.Pilot.Wightman.StressTensor.basis, `SpinGap.Pilot.Wightman.StressTensor.unit,
      `TensorWightman.QFT.TensorLabels.real_unit]
    IO.println "Coordinate and covariance paths 17"
    -- The product space uses one Haar measure and the common cutoff estimates.
    -- The two totality criteria retain separate analytic boundary arguments.
    audit checked `SpinGap.finite_order [
      `SpinGap.jet, `TensorWightman.SchwartzIntegral.jet,
      `TensorWightman.SchwartzIntegral.DerivSpace]
    audit checked `SpinGap.cutoff [
      `SpinGap.Momenta, `TensorWightman.Residual.cutoff, `TensorWightman.Residual.haarP,
      `TensorWightman.Residual.bumpP, `TensorWightman.Residual.mask]
    audit checked `SpinGap.cutoff_bounds [
      `TensorWightman.Residual.cutoff_bounds, `TensorWightman.Residual.conv_bound]
    audit checked `SpinGap.HeatProfile.test [
      `SpinGap.cutoff_product, `TensorWightman.Residual.cutoff_product,
      `TensorWightman.Residual.cutoff_jet_zero, `TensorWightman.Residual.cutoff_support]
    audit checked `SpinGap.HeatProfile.test_near [
      `SpinGap.cutoff_one, `TensorWightman.Residual.cutoff_one]
    audit checked `SpinGap.Tube.Family.total_of_boundary [
      `TensorWightman.QFT.Reeh.total_of_inner, `TensorWightman.QFT.Last.Total.test]
    audit checked `SpinGap.Tube.Family.total [
      `SpinGap.Tube.Family.total_of_boundary, `SpinGap.Tube.Product.field_zero]
    audit checked `SpinGap.Tube.Family.sample_total [
      `SpinGap.Tube.Family.total_of_boundary, `SpinGap.Tube.Product.samples_zero]
    IO.println "Cutoff and density paths 8"
    -- A convergent sequence needs no separate Baire argument. All three
    -- applications use the same Baire theorem for Schwartz spaces.
    audit checked `SpinGap.Pilot.Limits.continuous_limit [
      `SpinGap.Pilot.Limits.uniform_at_zero, `SpinGap.Pilot.Limits.bounded,
      `TensorWightman.QFT.Schwartz.test_bound, `TensorWightman.QFT.Schwartz.collect_family,
      `TensorWightman.QFT.Schwartz.baire]
    audit checked `SpinGap.Pilot.Multi.first_of_dense [`TensorWightman.QFT.Schwartz.baire]
    audit checked `SpinGap.Pilot.Fock.Slot.integral [
      `SpinGap.Pilot.Fock.bounded_linear, `TensorWightman.QFT.Schwartz.baire]
    IO.println "Schwartz space Baire paths 3"
    let totals ← IO.mkRef (0, 0, 0, 0, 0)
    let sharedTotals ← IO.mkRef (0, 0, 0)
    LayerChecks.verify {
      known := fun n => do
        unless fresh.contains n do throw <| IO.userError s!"Unknown earlier declaration {n}"
        totals.modify fun (k,t,a,r,e) => (k+1,t,a,r,e)
      proof := fun n => do
        unless fresh[n]? matches some (.thmInfo _) do
          throw <| IO.userError s!"Missing earlier theorem {n}"
        totals.modify fun (k,t,a,r,e) => (k,t+1,a,r,e)
      path := fun n required excluded => do
        -- Keep the historical layer lists intact. Follow the actual library
        -- implementations of any checkpoint now represented by an exact alias.
        let target ← implementation fresh n
        let checkpoints ← required.mapM (implementation fresh)
        for d in excluded do
          unless fresh.contains d do throw <| IO.userError s!"Unknown exclusion {d} for {n}"
        let extra := excluded.filterMap (libraryName? fresh)
        audit checked n checkpoints (excluded ++ extra)
        if target != n then audit checked target checkpoints (excluded ++ extra)
        let prior := projectPaths graph n
        let record := fun (role : String) (d name : Name) => do
          if name != d then
            IO.println <| String.intercalate "\t" ["Link", n.toString, role, d.toString,
              name.toString, if prior.contains d then "1" else "0"]
        record "root" n target
        for (d, name) in required.zip checkpoints do record "required" d name
        for d in excluded do
          if let some name := libraryName? fresh d then record "excluded" d name
        let moved := (required.zip checkpoints).countP fun p => p.1 != p.2
        sharedTotals.modify fun (a,b,c) =>
          (a + moved, b + extra.length, c + if target == n then 0 else 1)
        totals.modify fun (k,t,a,r,e) => (k,t,a+1,r+required.length,e+excluded.length)
    }
    let (sharedRequired, sharedExcluded, sharedRoots) ← sharedTotals.get
    unless sharedRequired == 680 && sharedExcluded == 80 && sharedRoots == 16 do
      throw <| IO.userError s!"Unexpected library counts {sharedRequired}, {sharedExcluded}, {sharedRoots}"
    IO.println s!"Library paths {sharedRoots} roots, {sharedRequired} required, {sharedExcluded} extra exclusions"
    let (k,t,a,r,e) ← totals.get
    IO.println s!"Earlier layers {k} name checks, {t} theorem checks, {a} paths, {r} required, {e} excluded"
  for (target, required) in observationPaths do
    unless fresh[target]? matches some (.thmInfo _) do
      throw <| IO.userError s!"Missing observation theorem {target}"
    audit checked target required
  IO.println s!"Observation proof paths {observationPaths.length}"
  IO.println s!"Verified {targets.length} named theorems and checked dependency paths"
  IO.println "Adapter kernel replay passed"
