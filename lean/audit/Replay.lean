import Lean.Replay
import Lean.Util.CollectAxioms
import Lean.Util.Path

/-! Independent consumer of the freshly built objects. This program is never imported by
the mathematical libraries. Its unit of coverage is a module, including private constants. -/
open Lean

private def project (n : Name) : Bool :=
  Name.isPrefixOf `FinalLayer n || Name.isPrefixOf `Paper n || Name.isPrefixOf `Unconditional n

private def checkedClosure (env : Environment) (roots : Array Name) : IO NameSet := do
  let (_, s) := ((roots.forM CollectAxioms.collect).run env).run {}
  for n in s.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do
      throw <| IO.userError s!"Unexpected axiom: {n}"
  IO.println s!"Axioms: {s.axioms.qsort Name.quickLt}"
  return s.visited

/-- Regression guards for the concrete argument. This checks dependency paths,
not the mathematical interpretation of a hypothesis. -/
private def checkPath (env : Environment) (root : Name) (required : Array Name) : IO Unit := do
  let some (.thmInfo _) := env.toKernelEnv.find? root
    | throw <| IO.userError s!"Missing theorem {root}"
  let (_, s) := ((CollectAxioms.collect root).run env).run {}
  for n in required do
    unless s.visited.contains n do throw <| IO.userError s!"{root} no longer uses {n}"
  for n in #[`FinalLayer.sampling_of_regions, `FinalLayer.LayerBoxes, `FinalLayer.PairRecords,
             `FinalLayer.MarkedSweep, `FinalLayer.Round] do
    if s.visited.contains n then throw <| IO.userError s!"{root} uses legacy interface {n}"
  if Name.isPrefixOf `FinalLayer.Repaired root then
    for n in #[`FinalLayer.spans, `FinalLayer.allSides, `FinalLayer.LayerInput,
               `FinalLayer.swapFlow, `FinalLayer.localWeight] do
      if s.visited.contains n then throw <| IO.userError s!"{root} uses superseded definition {n}"
  for n in s.visited do
    if Name.isPrefixOf `Paper.VacuityAudit n then
      throw <| IO.userError s!"{root} uses the negative control {n}"
  IO.println s!"Dependency check: {root} uses {required}"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let roots := if args.contains "Paper" then #[`FinalLayer, `Paper, `Unconditional] else #[`FinalLayer]
  let env ← importModules (roots.map fun n => { module := n }) {}
  let mut external := #[]
  let mut batches := #[]
  let mut names := #[]
  let mut seen : Std.HashMap Name ConstantInfo := {}
  let mut thms := 0
  let mut mods := 0
  let mut unsafeNames := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if project mod then
      unless args.contains mod.toString do throw <| IO.userError s!"Unlisted module: {mod}"
      mods := mods + 1
      for i in data.imports do
        unless project i.module || i.runtimeOnly do external := external.push i
      let mut decls : Std.HashMap Name ConstantInfo := {}
      for ci in data.constants do
        if ci.isUnsafe || ci.isPartial then
          unsafeNames := unsafeNames.push ci.name
          continue
        if let .axiomInfo _ := ci then
          throw <| IO.userError s!"Project axiom: {ci.name}"
        if decls.contains ci.name then
          throw <| IO.userError s!"Duplicate project constant: {ci.name}"
        -- Sibling modules can independently generate the same equation theorem.
        -- Share a replay only if the entire TheoremVal, including its proof, agrees.
        if let some prev := seen[ci.name]? then
          match prev, ci with
          | .thmInfo a, .thmInfo b => if a == b then continue
          | _, _ => pure ()
          throw <| IO.userError s!"Conflicting project declarations: {ci.name}"
        seen := seen.insert ci.name ci
        if let .thmInfo _ := ci then thms := thms + 1
        decls := decls.insert ci.name ci
        names := names.push ci.name
      batches := batches.push decls
  unless args.length == mods do throw <| IO.userError "Module count mismatch"
  IO.println s!"{mods} modules, {names.size} constants, {thms} theorem constants"
  IO.println s!"Compiler helpers excluded from replay: {unsafeNames.size}"
  let used ← checkedClosure env names
  for n in unsafeNames do
    if used.contains n then throw <| IO.userError s!"Used unsafe declaration {n}"
  if args.contains "Paper" then
    checkPath env `Paper.MainTheorems.concrete_theorem1_retained
      #[`Paper.LocalEstimateConcrete.concrete_two_point_estimate,
        `Paper.FixedInterfaces.strict_sampling_of_regions, `Paper.Sampler.hybridDist_prefixChange,
        `Paper.MainTheorems.step_error_strictRegionalSite, `Paper.SphereAxis.concreteAxisLaw]
    checkPath env `Paper.FixedCount.fixed_count_retained
      #[`Paper.AdaptiveWindow.full_history, `Paper.MainTheorems.concrete_theorem1_retained,
        `Paper.FixedCount.mode_mass]
    checkPath env `Paper.MainTheorems.concrete_theorem2_channel
      #[`Paper.MainTheorems.concrete_theorem1_retained, `Paper.ChannelsConcrete.noisyCircuit_tv_reduction]
    checkPath env `Paper.Strip.query_cut_polynomial
      #[`Paper.Strip.query_cut, `Paper.Strip.query_inside, `Paper.Strip.query_sublist,
        `Paper.MainTheorems.backward_cone_strip_height, `Paper.AdaptiveWindow.strip_factor]
    checkPath env `Paper.GatePrecision.estimate_error
      #[`Paper.Strip.joint_on_backwardCone, `Paper.GatePrecision.amplitude_bounds,
        `Paper.GatePrecision.coeff_error, `Paper.GatePrecision.gate_count]
    checkPath env `Paper.IntegerQuery.output_law
      #[`Paper.IntegerQuery.output_iff, `Paper.IntegerQuery.draw_kernel,
        `Paper.IntegerQuery.run_eq, `Paper.IntegerQuery.numerator_eq]
    checkPath env `Paper.Consequences.eventual_nonunital
      #[`Paper.FinitePrecision.concrete_dyadic_retained, `Paper.FinitePrecision.dyadic_channel,
        `Paper.MainTheorems.concrete_prediction_bound, `Paper.Sampler.WindowRule.law_tv_bound,
        `Paper.GatePrecision.estimate_error, `Paper.IntegerQuery.output_law,
        `Paper.ChannelsConcrete.nonunital_gammaEff_pos, `FinalLayer.transition_precision]
    checkPath env `Paper.Consequences.concrete_fixed_count
      #[`Paper.FixedCount.mode_mass, `Paper.Consequences.maskTV_integrable,
        `Paper.IntegerQuery.output_law, `Paper.GatePrecision.estimate_error,
        `Paper.LocalEstimateConcrete.concrete_two_point_estimate]
    checkPath env `Paper.Readout.finite_nonunital
      #[`Paper.Readout.mask_tv, `Paper.Readout.fill_tv, `Paper.Readout.finite_channel,
        `Paper.FinitePrecision.dyadic_channel, `Paper.GatePrecision.estimate_error,
        `Paper.IntegerQuery.output_law, `Paper.Consequences.feasible_windows]
    checkPath env `FinalLayer.Repaired.unconditional_retained_and_fill
      #[`FinalLayer.Repaired.sampling_of_regions, `FinalLayer.Repaired.rowSampler_regionalSite,
        `FinalLayer.Repaired.concrete_layerBoxes]
    checkPath env `FinalLayer.Repaired.unconditional_depolarized_sampling
      #[`FinalLayer.Repaired.unconditional_retained_and_fill,
        `FinalLayer.Repaired.depolarizedOutput_eq_noisyOutput]
    checkPath env `FinalLayer.Repaired.unconditional_channel_sampling
      #[`FinalLayer.Repaired.unconditional_retained_and_fill,
        `FinalLayer.Repaired.povmProb_eq_mask_expansion, `FinalLayer.Repaired.circuitMeasure_absorb_rotations]
    checkPath env `FinalLayer.Repaired.unconditional_finite_precision_budget
      #[`FinalLayer.Repaired.unconditional_channel_sampling, `FinalLayer.Repaired.total_error_budget]
    -- ArXiv theorem paths
    checkPath env `Paper.SpecialHaar.gateSU_haar
      #[`Paper.SpecialHaar.toSpecial_mul,
        `Paper.SpecialHaar.measurable_toSpecial]
    checkPath env `Paper.SpecialRefined.refined
      #[`Paper.SpecialRefined.retained_transfer,
        `Paper.SpecialHaar.circuit_preserving,
        `Paper.PhaseCircuit.born_eq,
        `Paper.TheoremTwo.bounds,
        `Paper.BandColumns.condCovOn_max,
        `Paper.BandColumns.concrete_two_point_columns,
        `Paper.LocalEstimateConcrete.concrete_two_point_estimate,
        `Paper.BandChain.rowSampler_residual_bound,
        `Paper.BandRow.row_bound,
        `Paper.BandReserve.whole_bound,
        `Paper.BandReserve.stage_discount,
        `Paper.BandIncrement.residual_extend,
        `Paper.SingleSiteConcrete.lower_half_mask_coupling,
        `Paper.BandMask.block_bound,
        `Paper.BandTail.iterate_offset,
        `Paper.BandTail.average_offset,
        `Paper.BandCorner.corner_sum,
        `Paper.BandTail.absorb_window]
    checkPath env `Paper.ArxivTwo.depolarizing
      #[`Paper.ArxivTwo.channel,
        `Paper.PhaseReady.ready,
        `Paper.BandChain.rounded_bound,
        `Paper.BandMask.block_bound,
        `Paper.BandRow.row_bound,
        `Paper.BandAggregate.aggregate,
        `Paper.SpecialReadout.change_variables,
        `Paper.PhaseCircuit.born_eq,
        `Paper.SpecialHaar.project_phase,
        `Paper.Readout.readout_rounding,
        `Paper.IntegerQuery.output_law,
        `Paper.GatePrecision.estimate_error,
        `Paper.ChannelsConcrete.table1_depolarizing]
    checkPath env `Paper.ArxivTwo.constant_count
      #[`Paper.BandReadout.mask_first_moment,
        `Paper.Consequences.feasible_windows,
        `Paper.ArxivTwo.channel_at]
    checkPath env `Paper.SpecialMarginal.marginals
      #[`Paper.SpecialMarginal.encoded_mean,
        `Paper.FixedCount.mode_mass,
        `Paper.PhaseReady.ready,
        `Paper.IntegerQuery.output_law,
        `Paper.SpecialHaar.circuit_preserving]
    checkPath env `Paper.SpecialNonunital.inverse_polynomial
      #[`Paper.ArxivTwo.channel,
        `Paper.ChannelsConcrete.nonunital_gammaEff_pos,
        `Paper.Consequences.feasible_windows]
    checkPath env `Paper.ProductSampler.sampling
      #[`Paper.ProductEffects.hybrid_readout,
        `Paper.ProductKernel.expansion,
        `Paper.ProductRounding.tv_le,
        `Paper.ProductLaw.rounding,
        `Paper.SpecialReadout.dominated,
        `Paper.PhaseReady.ready]
    checkPath env `Paper.ArxivObservable.diagonal
      #[`Paper.ProductEffects.post_depolarizing,
        `Paper.ProductSampler.sampling_at,
        `Paper.ObservableMean.centered_second_moment,
        `Paper.ObservableMean.integral_rounded_bound]
    checkPath env `Paper.PairedParity.half_error
      #[`Paper.PairedParity.product_rank,
        `Paper.PairedParity.orthogonal,
        `Paper.PairedParity.diagonal_error,
        `Paper.WalshRank.frobenius_lower]
    checkPath env `Paper.ArxivBounds.both
      #[`Paper.SpecialRefined.refined,
        `Paper.SpecialRefined.filled_le_retained,
        `Paper.ArxivBounds.compare]
    checkPath env `Paper.ColumnContract.run_eq
      #[`Paper.GateHistory.expansion,
        `Paper.GateHistory.amplitude,
        `Paper.ColumnContract.run_eq_sum,
        `Paper.ColumnContract.regroup,
        `Paper.ColumnLocal.local_eq,
        `Paper.GateHistory.state_local,
        `Paper.ColumnPack.sum_packed,
        `Paper.ColumnPack.address_injective,
        `Paper.ColumnDP.execute_eq,
        `Paper.ColumnDP.message]
    checkPath env `Paper.ColumnProfile.profile
      #[`Paper.ColumnSweep.setup_covers,
        `Paper.ColumnSweep.scan_bound,
        `Paper.ColumnSample.resource,
        `Paper.ColumnDP.execute_within,
        `Paper.ColumnArithmetic.correct,
        `Paper.ColumnOracle.gate_bits,
        `Paper.ColumnOracle.noise_bits,
        `Paper.ColumnPack.query_width,
        `Paper.Strip.query_inside,
        `Paper.Strip.query_sublist]
    checkPath env `Paper.ColumnBitDraw.draw_spec
      #[`Paper.ColumnBitDraw.event_spec,
        `Paper.ColumnFactorBits.cell_spec,
        `Paper.ColumnFactorBits.gate_product_spec,
        `Paper.ColumnFactorBits.site_product_spec,
        `Paper.ColumnRefine.refine_execute,
        `Paper.ColumnArithmetic.mul_spec,
        `Paper.ColumnArithmetic.add_spec,
        `Paper.ColumnArithmetic.threshold_spec,
        `Paper.BinaryCost.times_spec,
        `Paper.BinaryCost.minus_spec,
        `Paper.BinaryCost.plus_spec,
        `Paper.BinaryCost.signed_cost]
    checkPath env `Paper.ColumnTime.per_seed
      #[`Paper.ColumnTime.oracle_bound,
        `Paper.ColumnProgram.execute_spec,
        `Paper.ColumnProgram.loadCode_eq,
        `Paper.ColumnOracle.round_cost,
        `Paper.ColumnBitSweep.run_spec,
        `Paper.ColumnBitDraw.draw_spec,
        `Paper.ColumnSample.resource,
        `Paper.ColumnSweep.step_bound,
        `Paper.ColumnSchedule.draw_cost,
        `Paper.ColumnDP.execute_ops,
        `Paper.ColumnDP.tables_bound,
        `Paper.ColumnLocal.products_le]
    checkPath env `Paper.ColumnTheorem.mean
      #[`Paper.ColumnProgram.law_eq,
        `Paper.ColumnAccuracy.accuracy,
        `Paper.ColumnAccuracy.pointwise,
        `Paper.ColumnNoise.depolarizing,
        `Paper.ColumnNoise.mask_error,
        `Paper.ColumnOracle.close,
        `Paper.ColumnSample.law,
        `Paper.ColumnReadout.law,
        `Paper.ColumnPrecision.output_law,
        `Paper.ColumnContract.run_eq,
        `Paper.ColumnPrecision.mass_error,
        `Paper.ColumnPrecision.rule_accuracy,
        `Paper.SpecialHaar.circuit_preserving]
    checkPath env `Paper.ColumnTheorem.polynomial_time
      #[`Paper.ColumnMean.ready,
        `Paper.TheoremTwo.comparison,
        `Paper.BandChain.rounded_bound,
        `Paper.ColumnMean.full_bound,
        `Paper.ColumnMean.short_bound,
        `Paper.ColumnParameters.choose,
        `Paper.ColumnParameters.align,
        `Paper.ColumnTime.align_rate,
        `Paper.ColumnTime.polynomial,
        `Paper.ColumnBudget.polynomial,
        `Paper.ColumnGrowth.poly_alphabet,
        `Paper.AdaptiveWindow.strip_factor,
        `Paper.ColumnTime.per_seed,
        `Paper.ColumnTheorem.mean,
        `Paper.ColumnReadout.seed_count,
        `Paper.ColumnOracle.inhabited_inputs]
  let base ← importModules external {}
  if base.header.moduleNames.any project then
    throw <| IO.userError "Project imported into replay base"
  -- Preserve module boundaries: siblings can generate identically named private splitters.
  -- Keep the checked kernel environment and discard the per-module elaborator name trie.
  let mut replayed := base
  for decls in batches do
    replayed := Environment.ofKernelEnv (← replayed.replay decls).toKernelEnv
  for n in names do
    unless (replayed.toKernelEnv.find? n).isSome do throw <| IO.userError s!"Replay missed {n}"
  IO.println s!"Kernel replay passed for {names.size} constants"
