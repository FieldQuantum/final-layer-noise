import Lean.Replay
import Lean.Util.CollectAxioms
import Lean.Util.Path

/-! Independent consumer of the freshly built objects. This program is never imported by
the mathematical libraries. Its unit of coverage is a module, including private constants. -/
open Lean

private def project (n : Name) : Bool :=
  Name.isPrefixOf `FinalLayer n || Name.isPrefixOf `Paper n ||
    Name.isPrefixOf `Unconditional n || n == `BandNoiseAudit

/-- Lean 4.19 emits unsafe declarations for specialization and lambda lifting.
An unsafe axiom with such a name must also have its compiled definition in this
same object. Every safe root is checked separately for use of excluded names. -/
private def compilerAxiom (data : ModuleData) (ax : AxiomVal) : Bool :=
  let generated := match ax.name with
    | .str _ suffix => ["_spec_", "_elambda_"].any fun p =>
        suffix.startsWith p && (suffix.drop p.length).isNat
    | _ => false
  ax.isUnsafe && generated && data.constants.any fun
    | .defnInfo d => d.safety == .unsafe && d.name == Name.mkStr ax.name "_cstage2"
    | _ => false

private def legacy := #[`FinalLayer.sampling_of_regions, `FinalLayer.LayerBoxes,
  `FinalLayer.PairRecords, `FinalLayer.MarkedSweep, `FinalLayer.Round,
  `FinalLayer.LayerInput, `FinalLayer.LayerEndpoint, `FinalLayer.RectanglePaths]

/-- Start with every current paper, band or repaired declaration, including private proofs.
The historical sources and the negative controls still receive the full axiom check. -/
private def checkedClosure (env : Environment) (roots active : Array Name) : IO NameSet := do
  let (_, current) := ((active.forM CollectAxioms.collect).run env).run {}
  for n in legacy do
    if current.visited.contains n then
      throw <| IO.userError s!"Current library uses legacy interface {n}"
  for n in current.visited do
    let fromControl := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]! == `Paper.VacuityAudit
      | none => false
    if fromControl || Name.isPrefixOf `Paper.VacuityAudit n then
      throw <| IO.userError s!"Current library uses the negative control {n}"
  let (_, s) := ((roots.forM CollectAxioms.collect).run env).run current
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
  for n in legacy do
    if s.visited.contains n then throw <| IO.userError s!"{root} uses legacy interface {n}"
  if Name.isPrefixOf `FinalLayer.Repaired root then
    for n in #[`FinalLayer.spans, `FinalLayer.allSides, `FinalLayer.LayerInput,
               `FinalLayer.swapFlow, `FinalLayer.localWeight] do
      if s.visited.contains n then throw <| IO.userError s!"{root} uses superseded definition {n}"
  -- These S3 statements must use the two-copy dense/sparse markings.
  -- The old exposed-side theorem remains a separate V2 regression target.
  if Name.isPrefixOf `Paper.ArxivDefect root || Name.isPrefixOf `Paper.ArxivPlanar root ||
     Name.isPrefixOf `Paper.ArxivFigure root then
    for n in #[`Paper.RouteRectangles.boundary, `Paper.ReviewWhole.Variable.defects,
               `Paper.RouteRectangles.physical_joint, `Paper.RouteRectangles.fourth_root_joint,
               `Paper.RouteRectangles.fourth_root_hole] do
      if s.visited.contains n then throw <| IO.userError s!"{root} uses the exposed-side path {n}"
  for n in s.visited do
    if Name.isPrefixOf `Paper.VacuityAudit n then
      throw <| IO.userError s!"{root} uses the negative control {n}"
  IO.println s!"Dependency check: {root} uses {required}"

/-- Siblings can each ask Lean to generate the same equational theorem.
Accept one kernel declaration only for structurally equal theorem records,
including the proof, universe parameters and mutual block. -/
private def sameEquation (a b : ConstantInfo) : Bool :=
  match a, b with
  | .thmInfo x, .thmInfo y =>
    match x.name with
    | .str _ suffix => suffix.startsWith "eq_" && (suffix.drop 3).isNat &&
        x == y && x.type.equal y.type && x.value.equal y.value
    | _ => false
  | _, _ => false

-- Small batches avoid deeply nested elaboration of sequential IO actions.
private def checkOriginal (env : Environment) : IO Unit := do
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
    checkPath env `Paper.SpecialUnitary.retained_bound
      #[`Paper.SpecialUnitary.transfer, `Paper.SpecialUnitary.representative,
        `Paper.SpecialUnitary.born_eq, `Paper.MainTheorems.concrete_theorem1_retained]
    checkPath env `Paper.LossCount.high_probability
      #[`Paper.LossCount.mode_lower, `Paper.LossCount.first_moment,
        `Paper.LossCount.condition, `Paper.SpecialUnitary.finite_retained,
        `Paper.SpecialUnitary.mask_integrable, `Paper.IntegerQuery.output_law]
    checkPath env `Paper.LossCount.fixed_of_band
      #[`BandAudit.precision, `Paper.LossCount.absorb_factor, `Paper.LossCount.condition]
    checkPath env `Paper.ReadoutSeeds.channel_bound
      #[`Paper.SpecialUnitary.prediction_transfer, `Paper.SpecialUnitary.born_eq,
        `Paper.MainTheorems.concrete_prediction_bound, `Paper.GatePrecision.estimate_error,
        `Paper.FinitePrecision.dyadic_channel_eq, `Paper.Readout.readout_rounding,
        `Paper.ReadoutSeeds.mask_law, `Paper.ReadoutSeeds.complete_law,
        `Paper.ReadoutSeeds.queries_eq, `Paper.ReadoutSeeds.simulate_law,
        `Paper.ReadoutSeeds.execute_law, `Paper.IntegerQuery.output_iff]
    checkPath env `Paper.InverseAccuracy.eventual_nonunital
      #[`Paper.ReadoutSeeds.channel_bound,
        `Paper.ChannelsConcrete.nonunital_gammaEff_pos,
        `Paper.InverseAccuracy.feasible_inverse_windows]
    checkPath env `Paper.SingleQubit.pauli_three_quarters
      #[`Paper.SingleQubit.tv_eq,
        `Paper.SingleQubit.noisyBorn_bit,
        `Paper.SingleQubit.probZero_pauli,
        `Paper.SingleQubit.law_bit]
    checkPath env `Paper.ProductBasis.channel_bound
      #[`Paper.SpecialUnitary.finite_retained,
        `Paper.ProductBasis.pointwise,
        `Paper.ReadoutSeeds.simulate_law,
        `Paper.Circuit.circuitState_absorb_singles]
    checkPath env `Paper.ObservableMean.channel_bound
      #[`Paper.ReadoutSeeds.channel_bound,
        `Paper.ObservableMean.mae_bound,
        `Paper.ObservableMean.empirical_variance,
        `Paper.ObservableMean.bias]
    checkPath env `Paper.Heterogeneous.haar_tv_reduction
      #[`Paper.Heterogeneous.common_mask_tv,
        `Paper.Heterogeneous.hybridNoisyBorn_eq_product,
        `Paper.Heterogeneous.post_stochastic]
    checkPath env `Paper.Contraction.query_contract_polynomial
      #[`Paper.Strip.query_cut_polynomial,
        `Paper.Contraction.contract_bound,
        `Paper.Contraction.forward_cost]
    checkPath env `Paper.ColumnPair.same_row_witness
      #[`Paper.ColumnPair.concrete_two_point_estimate,
        `Paper.ColumnPair.strict_local_pair,
        `Paper.ColumnPair.bound_holes]
    checkPath env `Paper.BandGeometry.sliding_reveal
      #[`Paper.LocalEstimateConcrete.concrete_two_point_estimate,
        `Paper.BandGeometry.sliding_two_point,
        `Paper.BandGeometry.complete_rows_lower]
    checkPath env `Paper.BandFlags.maskWeight_le_trials_of_flags
      #[`Paper.BandFlags.maskWeightOn_flags,
        `Paper.MainTheorems.maskWeight_split]
    checkPath env `Paper.BandClosure.strong_S1
      #[`BandAudit.one_target,
        `BandAudit.combine,
        `BandAudit.sum_target_bounds,
        `Paper.BandClosure.rate_exists]
    checkPath env `Paper.RoundingBridge.weighted_su
      #[`Paper.RoundingBridge.tv_additive,
        `Paper.FinitePrecision.window_average,
        `Paper.GatePrecision.rule_accuracy,
        `Paper.IntegerQuery.output_law,
        `Paper.FinitePrecision.dyadic_budget]

private def checkManuscript (env : Environment) : IO Unit := do
    checkPath env `Paper.BandConsequences.fixed
      #[`Paper.BandClosure.strong_S1,
        `Paper.RoundingBridge.weighted_su,
        `Paper.AdaptiveWindow.full_history,
        `Paper.LossCount.fixed_of_band]
    checkPath env `Paper.BandConsequences.channel
      #[`Paper.BandClosure.strong_S1, `Paper.RoundingBridge.shifted_transfer,
        `Paper.RoundingBridge.weighted_pointwise, `Paper.ReadoutSeeds.simulate_law,
        `Paper.SpecialUnitary.pointwise_channel, `BandAudit.precision]
    checkPath env `Paper.ReadoutApplications.basis_mean
      #[`Paper.ProductBasis.channel_bound, `Paper.ObservableMean.rounded_estimation,
        `Paper.ObservableMean.empirical_variance, `Paper.ReadoutSeeds.simulate_law]
    checkPath env `Paper.ReadoutApplications.heterogeneous
      #[`Paper.SpecialUnitary.finite_retained, `Paper.Heterogeneous.hybridNoisyBorn_tv,
        `Paper.Heterogeneous.common_mask_tv, `Paper.Circuit.circuitState_absorb_singles]
    checkPath env `Paper.Manuscript.readout
      #[`Paper.Manuscript.log_budget, `Paper.ReadoutSeeds.channel_bound]
    checkPath env `Paper.Manuscript.depolarizing
      #[`Paper.Manuscript.readout, `Paper.ChannelsConcrete.table1_depolarizing,
        `Paper.ReadoutSeeds.simulate_law]
    checkPath env `Paper.Manuscript.observable
      #[`Paper.Manuscript.log_budget, `Paper.ReadoutApplications.basis_mean,
        `Paper.ObservableMean.rounded_estimation]
    checkPath env `Paper.FullBand.retained
      #[`Paper.FullBand.physical,
        `Paper.BandAssembly.assemble,
        `Paper.BandChain.decomposition_twice,
        `Paper.SlidingCost.cost_le,
        `Paper.MaskAverage.block_error_trials,
        `Paper.BlockIteration.symBlockErr_le,
        `Paper.WholeCost.deleted,
        `Paper.ColumnPair.concrete_two_point_estimate,
        `Paper.LocalEstimateConcrete.concrete_two_point_estimate,
        `Paper.BandClosure.strong_S1,
        `Paper.RoundingBridge.shifted_transfer]
    checkPath env `Paper.FullBand.depolarized
      #[`Paper.SquareFar.noisyBorn_depolarizing,
        `Paper.MainTheorems.depol_tv_le_retained,
        `Paper.FullBand.physical]
    checkPath env `Paper.FullBand.channel
      #[`Paper.BandConsequences.channel,
        `Paper.FullBand.physical,
        `Paper.ReadoutSeeds.simulate_law]
    checkPath env `Paper.FullBand.fixed_count
      #[`Paper.BandConsequences.fixed,
        `Paper.FullBand.physical,
        `Paper.LossCount.mode_lower,
        `Paper.IntegerQuery.output_law]
    checkPath env `Paper.DepthProof.retained
      #[`Paper.DepthProof.uniform_scale,
        `Paper.DepthProof.shellInput,
        `Paper.DepthProof.one_copy,
        `Paper.DepthProof.record_price,
        `Paper.DepthGeometry.record_periods,
        `Paper.DepthProof.price_of_periods,
        `Paper.ContourPressure.record_pressure,
        `Paper.ContourWalk.counts,
        `Paper.ContourSplit.pressure_exp,
        `Paper.DepthCount.Walk.pressure_bounds,
        `Paper.DepthCount.Walk.weighted_sum,
        `Paper.ShellCut.record_bound,
        `Paper.ShellJoint.exists_first,
        `Paper.ShellTransfer.pairEstimate_of_oneCopy,
        `Paper.GroupAssembly.uniform_scale_of_oneCopy,
        `Paper.GroupCost.deleted_of_rate,
        `Paper.GroupCost.cost_le,
        `Paper.GroupAssembly.fair_tv,
        `Paper.CycleCircuit.born_transfer]
    checkPath env `Paper.Article.main
      #[`Paper.Article.sampling,
        `Paper.LiteralScale.uniform_scale,
        `Paper.LiteralPrice.one_copy,
        `Paper.CyclePrecision.Simulation.service,
        `Paper.CyclePrecision.Service.polynomial,
        `Paper.CyclePrecision.programLaw_tv,
        `Paper.CyclePrecision.Service.Model.invoke_eq,
        `Paper.CycleColumns.bitFromInput_law,
        `Paper.TensorCost.bitEvent_refines,
        `Paper.TensorCost.bitMachine_refines,
        `Paper.CyclePrecision.Service.Model.time_le,
        `Paper.CyclePrecision.Accuracy.worst_mean,
        `Paper.CycleColumns.bitFromInput_costAt,
        `Paper.CycleColumns.cost_polynomial]
    checkPath env `Paper.Article.global_observable
      #[`Paper.Article.sampling,
        `Paper.Article.corollary,
        `Paper.Article.depolarizing_estimate,
        `Paper.Article.from_draws,
        `Paper.BasisTrace.law_eq_hybrid,
        `Paper.EffectTableDepolarizing.Supplied.supplied,
        `Paper.EffectTableDepolarizing.program_cost,
        `Paper.ObservableProgram.scheduled_estimation,
        `Paper.ObservableProgram.estimation,
        `Paper.EffectSampler.table_tv,
        `Paper.EffectSampler.program_cost,
        `Paper.EffectSampler.budget_polynomial,
        `Paper.ObservableCost.total_polynomial,
        `Paper.EffectHybrid.tv_le,
        `Paper.EffectPrecision.Code.Valid.basis,
        `Paper.LabelCounts.counts_sum_tv,
        `Paper.CycleColumns.binaryLabels_cost,
        `Paper.LiteralScale.uniform_scale,
        `Paper.CycleEffectTable.machine_accurate]
    checkPath env `Paper.CyclePrecision.fixed_threshold
      #[`Paper.LiteralScale.uniform_scale,
        `Paper.CyclePrecision.fixed_of_scale,
        `Paper.CyclePrecision.high_of_scale,
        `Paper.CyclePrecision.fixedBound_mean,
        `Paper.CyclePrecision.keptLaw_tv,
        `Paper.LossCount.mode_lower,
        `Paper.CyclePrecision.failure_measurable]
    checkPath env `Paper.ArticleWindow.explicit
      #[`Paper.LiteralScale.uniform_scale,
        `Paper.ArticleWindow.bound_mean,
        `Paper.ArticleWindow.admissible,
        `Paper.ArticleWindow.cutoff_le,
        `Paper.ArticleWindow.before_le,
        `Paper.ArticleWindow.after_le,
        `Paper.ArticleWindow.retained_cost,
        `Paper.ArticleWindow.filled_cost]
    checkPath env `Paper.Article.product_basis
      #[`Paper.Article.sampling,
        `Paper.Article.service_trace,
        `Paper.Article.service_product,
        `Paper.ArticleEvaluator.estimation,
        `Paper.ArticleEvaluator.Model.output,
        `Paper.ArticleEvaluator.execute_eq,
        `Paper.ObservableProgram.costed_estimation_of_bound,
        `Paper.EffectTableDepolarizing.Access.Regular.mean,
        `Paper.EffectTableDepolarizing.Access.polynomial,
        `Paper.EffectSampler.Service.mean,
        `Paper.EffectSampler.Service.polynomial,
        `Paper.LiteralScale.uniform_scale,
        `Paper.Article.workBound_poly]
    checkPath env `Paper.Article.readout
      #[`Paper.Article.sampling,
        `Paper.EffectSampler.Simulation.service,
        `Paper.EffectSampler.Service.worst_mean,
        `Paper.CyclePrecision.Simulation.service,
        `Paper.CyclePrecision.Accuracy.worst_mean]
    checkPath env `Paper.ReviewBlockorder.uniform_access
      #[`Paper.ReviewBlockorder.dominate,
        `Paper.ReviewBlockorder.cptp_iff,
        `Paper.ReviewBlockorder.physical,
        `Paper.EffectSampler.table_tv,
        `Paper.LiteralScale.uniform_scale,
        `Paper.ReviewBlockorder.bound_mean]
    checkPath env `Paper.ReviewOracle.sampling
      #[`Paper.ReviewOracle.masked_service,
        `Paper.ReviewOracle.filled_accuracy,
        `Paper.ArticleWindow.before_le,
        `Paper.ArticleWindow.after_le,
        `Paper.LiteralScale.uniform_scale]
    checkPath env `Paper.AllToAll.uniform_sampling_exists
      #[`Paper.AllToAll.uniform_sampling_sufficientDepth,
        `Paper.AllToAll.uniform_sampling_log,
        `Paper.AllToAll.uniform_sampling_of_mass,
        `Paper.AllToAll.uniform_fixed_of_mass,
        `Paper.AllToAll.uniform_noise_of_mass,
        `Paper.AllToAll.mean_of_square]
    checkPath env `Paper.Empirical.Binary.figure_four
      #[`Paper.Empirical.Binary.physical_bound,
        `Paper.Empirical.Binary.filled_bound,
        `Paper.Empirical.Binary.target_flags,
        `Paper.Empirical.Binary.target_readout]

private def checkPrecision (env : Environment) : IO Unit := do
    checkPath env `Paper.DepthProof.Precision.finite_exact
      #[`Paper.DepthProof.Precision.script_exact,
        `Paper.DepthProof.Precision.column_certificate]
    checkPath env `Paper.Article.fixed_accuracy
      #[`Paper.Article.main,
        `Paper.CyclePrecision.Simulation.service,
        `Paper.LiteralScale.uniform_scale]
    checkPath env `Paper.Article.nonunital
      #[`Paper.Article.sampling,
        `Paper.Article.sufficient_eventually,
        `Paper.Article.uniformRate_le,
        `Paper.BlochRate.nonunital_all_bases,
        `Paper.LiteralScale.uniform_scale]
    checkPath env `Paper.DepthProof.Corner.grouped_retained
      #[`Paper.DepthProof.Corner.grouped_scale,
        `Paper.DepthProof.Corner.grouped_error,
        `Paper.DepthProof.Corner.grouped_sum,
        `Paper.DepthProof.Corner.target,
        `Paper.DepthProof.Corner.position_sum,
        `Paper.DepthProof.one_copy]
    checkPath env `Paper.ReviewBlockorder.channel
      #[`Paper.ReviewBlockorder.readout_of_cptp,
        `Paper.ReviewBlockorder.cptp_iff,
        `Paper.ReviewBlockorder.accurate,
        `Paper.ReviewBlockorder.explicit,
        `Paper.LiteralScale.uniform_scale]
    checkPath env `Paper.Article.observable_proposition
      #[`Paper.ArticleEvaluator.estimation,
        `Paper.EffectSampler.Service.mean,
        `Paper.Article.sampling]
    checkPath env `Paper.ReviewWhole.Variable.physical_hole
      #[`Paper.ReviewWhole.Variable.joint,
        `Paper.ReviewWhole.Variable.local_moments,
        `Paper.ReviewWhole.measured_pair,
        `Paper.ReviewWhole.pair_of_joint]
    checkPath env `Paper.AllToAll.mean_tv_log_rate
      #[`Paper.AllToAll.mean_tv_tendsto_zero,
        `Paper.AllToAll.uniform_sampling_log]
    checkPath env `Paper.ReviewOracle.original_fixed
      #[`Paper.LiteralScale.uniform_scale,
        `Paper.ReviewOracle.original_mean,
        `Paper.ReviewOracle.original_runtime]
    checkPath env `Paper.ReviewS8square.comparison
      #[`Paper.ReviewS8square.inverse_power,
        `Paper.ReviewS8square.ideal_error_zero,
        `Paper.SquareFar.Scheduled.far_uniform_limit,
        `Paper.LiteralScale.uniform_scale]
    checkPath env `Paper.Methods.main_inequalities
      #[`Paper.Methods.sharp_scale,
        `Paper.Methods.physical_parameters,
        `Paper.MaskAverage.block_error_trials]
    checkPath env `Paper.Empirical.Patch.estimate_bound
      #[`Paper.Empirical.Patch.estimate_mask,
        `Paper.Empirical.Patch.target_eq,
        `Paper.Empirical.Patch.restore_stochastic,
        `Paper.Empirical.Patch.exact_mask]
    checkPath env `Paper.ReviewIterate.Hardware.rate31
      #[`Paper.ReviewIterate.Regression.rates]
    checkPath env `Paper.Article.constant_mean
      #[`Paper.Article.main,
        `Paper.OracleInput.mask_mean,
        `Paper.Article.witness,
        `Paper.CyclePrecision.Service.exists_regular]
    checkPath env `Paper.Article.inverse_accuracy
      #[`Paper.Article.main,
        `Paper.ReviewS8square.rate_at_size,
        `Paper.ReviewS8square.mean_lost_count,
        `Paper.Article.witness]
    checkPath env `Paper.Empirical.Calibration.tail_score
      #[`Paper.Empirical.Calibration.retained_score_bounds,
        `Paper.Empirical.Calibration.fair_score]
    checkPath env `Paper.Empirical.Patch.proposal_block
      #[`Paper.Empirical.Patch.before_prod]
    checkPath env `Paper.ReviewIterate.Hardware.percentages
      #[`Paper.ReviewIterate.Hardware.rate31,
        `Paper.ReviewIterate.Hardware.rate83,
        `Paper.ReviewIterate.Hardware.rate67,
        `Paper.ReviewIterate.Regression.rates]
    checkPath env `Paper.ReviewS8square.necessary_inverse
      #[`Paper.ReviewS8square.inverse_power,
        `Paper.Article.readout]
    checkPath env `Paper.ReviewS8square.shift_decay
      #[`Paper.ReviewS8square.deltaSite_le_tv,
        `Paper.LiteralScale.uniform_scale]
    checkPath env `Paper.FigureOne.empirical_mean
      #[`Paper.FigureOne.spins]

private def checkApplications (env : Environment) : IO Unit := do
    checkPath env `Paper.ReviewIterate.Dense.online_bulk
      #[`Paper.ReviewIterate.Compact.online_row,
        `Paper.Empirical.Cuts.Routing.slots_bound,
        `Paper.Empirical.Cuts.Routing.slots_eq,
        `Paper.Empirical.Cuts.Routing.joint_common,
        `Paper.Empirical.Cuts.Routing.tight_expectation]
    checkPath env `Paper.Empirical.Calibration.calibration_table
      #[`Paper.Empirical.USTC.rates31,
        `Paper.Empirical.USTC.rates83,
        `Paper.Empirical.Idle.sycamore_rounding,
        `Paper.Empirical.Idle.sycamore_interval]
    checkPath env `Paper.Empirical.Calibration.singleton_interval
      #[`Paper.Empirical.Calibration.singleton_sum,
        `Paper.Empirical.Calibration.tail_score]
    checkPath env `Paper.Empirical.Patch.Split.proposal_kernel
      #[`Paper.Empirical.Patch.proposal_block,
        `Paper.Empirical.Patch.Split.block_kernel]
    checkPath env `Paper.WalshProduct.controlled_lower
      #[`Paper.WalshProduct.physical_product_lower,
        `Paper.WalshProduct.cz_observable]
    checkPath env `Paper.Article.binary_accuracy
      #[`Paper.AccuracyInput.read_spec,
        `Paper.AccuracyInput.budget,
        `Paper.Article.sampling]
    checkPath env `Paper.RouteCostModel.physical
      #[`Paper.RouteCostModel.service_budget,
        `Paper.RouteCostModel.call_count,
        `Paper.RouteCostModel.arithmetic,
        `Paper.RouteCostModel.supplied_law]
    checkPath env `Paper.RouteBudget.article
      #[`Paper.RouteBudget.allocate,
        `Paper.RouteBudget.depolarizing_mean,
        `Paper.RouteBudget.readout_mean,
        `Paper.RouteBudget.physical_label_coupling,
        `Paper.RouteBudget.basis_chain]
    checkPath env `Paper.RouteLogBits.mask_run
      #[`Paper.RouteLogBits.cube]
    checkPath env `Paper.RouteNonunital.readout
      #[`Paper.RouteNonunital.effective_eq,
        `Paper.ReviewBlockorder.channel]
    checkPath env `Paper.RouteRectangles.fourth_root_program
      #[`Paper.RouteRectangles.sampling]
    checkPath env `Paper.RouteRectangles.enlarged_program
      #[`Paper.RouteRectangles.sampling]
    checkPath env `Paper.RouteDual.path_boundary_curve
      #[`Paper.RouteDual.ordered_cut,
        `Paper.RouteDual.rim_connected]
    checkPath env `Paper.RouteBond.simultaneous_paths
      #[`Paper.RouteBond.simple_eight_path,
        `Paper.RouteBond.gap_le_steps]
    checkPath env `Paper.RouteContour.record_pressure
      #[`Paper.RouteContour.decompose_walls,
        `Paper.RouteContour.survivor_exact]
    checkPath env `Paper.RouteAreas.ordinary_cutoff
      #[`Paper.RouteAreas.doubled_rectangle]
    checkPath env `Paper.RouteSigned.physical_counted
      #[`Paper.RouteSigned.best_color]
    checkPath env `Paper.DepthProof.Front.holder_recurrence_log
      #[`Paper.DepthProof.Front.holder_step,
        `Paper.DepthProof.holder_mix,
        `Paper.DepthProof.eta_lt_one]
    checkPath env `Paper.DepthGeometry.MissGrid.record_neighbor_zero
      #[`Paper.DepthGeometry.MissGrid.facing_middle,
        `Paper.DepthGeometry.MissGrid.neighbor_changes]
    checkPath env `Paper.DepthProof.ExactSchedule.analytic_minimum
      #[`Paper.DepthProof.ExactSchedule.margin_interval,
        `Paper.DepthProof.ExactSchedule.value_interval]
    checkPath env `Paper.RouteSphere.nonzero_ae
      #[`Paper.RouteSphere.last_expansion,
        `Paper.RouteSphere.affine_null,
        `Paper.RouteSphere.zero_set]
    checkPath env `Paper.RouteConditional.sparse_survival
      #[`Paper.RouteConditional.sparse_losses,
        `Paper.RouteConditional.uniform_survival,
        `Paper.RouteConditional.independent_survival]
    checkPath env `Paper.RouteQuantifiers.root_program
      #[`Paper.RouteQuantifiers.root_word]
    checkPath env `Paper.RouteClifford.crossing_gap
      #[`Paper.RouteClifford.empirical_interval]

private def checkQuantifiers (env : Environment) : IO Unit := do
    checkPath env `Paper.Article.complete
      #[`Paper.LiteralScale.uniform_scale,
        `Paper.LiteralPrice.one_copy,
        `Paper.LiteralPeriods.record_periods,
        `Paper.LiteralSigned.joint_of_oneCopy,
        `Paper.RouteContour.record_pressure,
        `Paper.DepthProof.price_physical_holder,
        `Paper.RoutePrior.induction_on_first,
        `Paper.LiteralScale.edge_sum,
        `Paper.CyclePrecision.high_of_scale,
        `Paper.EffectSampler.Simulation.service,
        `Paper.Article.binary_of_simulation,
        `Paper.Article.constant_of_oracle,
        `Paper.Article.programs_of_simulations]
    checkPath env `Paper.LiteralScale.uniform_scale
      #[`Paper.LiteralPrice.one_copy,
        `Paper.LiteralSigned.joint_of_oneCopy,
        `Paper.RouteReveal.whole,
        `Paper.RouteReveal.sliding_mean,
        `Paper.RouteReveal.physical_order,
        `Paper.RouteReveal.success_pattern,
        `Paper.RoutePrior.sphere_rate,
        `Paper.RoutePrior.induction_on_first,
        `Paper.RoutePrior.fixed_tail,
        `Paper.LiteralScale.mask_bound,
        `Paper.LiteralScale.edge_sum,
        `Paper.GroupChain.decomposition_twice,
        `Paper.RoutePrior.scale_from_three]
    checkPath env `Paper.LiteralPrice.one_copy
      #[`Paper.LiteralPeriods.record_common_zero,
        `Paper.DepthGeometry.MissGrid.record_neighbor_zero,
        `Paper.DepthProof.Front.holder_recurrence,
        `Paper.DepthProof.Front.holder_step,
        `Paper.RouteContour.record_pressure,
        `Paper.RouteContour.decompose_walls,
        `Paper.RouteContour.survivor_exact,
        `Paper.DepthCount.Walk.weighted_sum]
    checkPath env `Paper.LiteralSigned.joint_of_oneCopy
      #[`Paper.RouteSigned.surviving_card,
        `Paper.RouteSigned.counted_cost,
        `Paper.LiteralSigned.conflict_budget,
        `Paper.LiteralSigned.available_le]
    checkPath env `Paper.OperationalUniform.reciprocal_counterexample
      #[`Paper.OperationalUniform.mean_lower,
        `Paper.OperationalUniform.three_bases_lower,
        `Paper.OperationalUniform.bloch_identity,
        `Paper.OperationalUniform.signedKernel_cancel,
        `Paper.OperationalUniform.schedule_rotation]
    checkPath env `Paper.OperationalUniform.haarMean_tv_iff
      #[`Paper.OperationalUniform.mean_tv_iff,
        `Paper.OperationalUniform.necessary_count,
        `Paper.OperationalUniform.sufficient_count,
        `Paper.AllToAll.uniform_sampling_log]
    checkPath env `Paper.OperationalUniform.uniform_sampling_u4
      #[`Paper.OperationalUniform.noisy_transfer]
    checkPath env `Paper.RouteConditional.Hidden.hidden_decay
      #[`Paper.RouteConditional.Hidden.hidden_bit,
        `Paper.RouteConditional.Hidden.correction_zero]
    checkPath env `Paper.RouteClifford.signed_batch
      #[`Paper.RouteClifford.forget_signed,
        `Paper.RouteClifford.unsigned_retained,
        `Paper.RouteClifford.figure_batch]
    checkPath env `Paper.RouteDual.geometric_boundary
      #[`Paper.RouteDual.edge_frontier_iff]
    checkPath env `Paper.RouteInterior.meanTV_limit
      #[`Paper.RouteInterior.grid_separated,
        `Paper.RoutePacking.fixed_string]
    checkPath env `Paper.Empirical.ProtocolSum.marked_score
      #[`Paper.Empirical.ProtocolSum.scan_reduced,
        `Paper.Empirical.ProtocolSum.output_reduced]
    checkPath env `Paper.ShallowUniform.coefficient_counterexample
      #[`Paper.ShallowUniform.shallow_limit,
        `Paper.ShallowUniform.deep_limit,
        `Paper.ShallowMoment.single_site,
        `Paper.ShallowPack.packing,
        `Paper.ShallowUniform.ensemble_bounds,
        `Paper.ShallowUniform.budget_diverges]
    checkPath env `Paper.OperationalCost.service_bound
      #[`Paper.OperationalCost.keep_simulates,
        `Paper.OperationalCost.run_simulates,
        `Paper.RouteCostModel.service_budget]
    checkPath env `Paper.OperationalBinary.physical
      #[`Paper.OperationalBinary.scan_cost,
        `Paper.OperationalBinary.auxiliary,
        `Paper.AccuracyInput.budget,
        `Paper.OperationalCost.keep_simulates,
        `Paper.OperationalCost.run_simulates,
        `Paper.RouteCostModel.service_budget,
        `Paper.OperationalCost.laws,
        `Paper.LiteralScale.uniform_scale,
        `Paper.ReviewOracle.masked_service,
        `Paper.ReviewOracle.filled_accuracy]
    checkPath env `Paper.ProtocolWeight.Coupled.replay
      #[`Paper.ProtocolWeight.Coupled.tv_mean,
        `Paper.ProtocolWeight.Coupled.xeb_mean,
        `Paper.ProtocolWeight.Device.invisible,
        `Paper.ProtocolWeight.Plan.unbiased,
        `Paper.ProtocolWeight.Coupled.iid_product,
        `Paper.ProtocolWeight.Coupled.record_bits,
        `Paper.ProtocolWeight.Coupled.forget_bits,
        `Paper.ProtocolWeight.Coupled.given_lists]

private def checkArxivS3 (env : Environment) : IO Unit := do
    checkPath env `Paper.ArxivDefect.fourth_root_joint
      #[`Paper.ArxivDefect.estimate,
        `Paper.ArxivJoint.fourth_entropy,
        `Paper.ArxivJoint.series,
        `Paper.ArxivJoint.partition,
        `Paper.ArxivJoint.physical_sum,
        `Paper.ArxivPlanar.marks_pair,
        `Paper.ArxivBoundaryMark.defects,
        `Paper.ArxivJoint.assigned_pattern,
        `Paper.ArxivJoint.physical_separation,
        `Paper.ArxivBox.select,
        `Paper.ArxivRectangle.select_local,
        `Paper.ArxivBox.Sparse.least_shell,
        `Paper.ArxivPattern.joint_pattern,
        `Paper.ArxivPattern.one_copy,
        `Paper.ArxivPattern.split_projection,
        `Paper.ReviewSlideCyclic.Setup.product_le,
        `Paper.RouteRectangles.largest,
        `Paper.RouteRectangles.bit_normalization]
    checkPath env `Paper.ArxivBox.auxiliary
      #[`Paper.ArxivBox.uniform,
        `Paper.ArxivBox.select_physical,
        `Paper.ArxivBox.absorb,
        `Paper.ArxivRectangle.Branch.extend,
        `Paper.ArxivBox.Sparse.least_shell,
        `Paper.ReviewSlideCyclic.family_suppression]
    checkPath env `Paper.ArxivPattern.restricted_mass
      #[`Paper.ArxivPattern.endpoint_mean,
        `Paper.ArxivPattern.restricted_eq]
    checkPath env `Paper.ArxivPlanar.path_boundary
      #[`Paper.ArxivBoundaryMark.marked,
        `Paper.RouteDual.path_boundary_curve]
    checkPath env `Paper.ArxivPlanar.measurement_mobius
      #[`Paper.ArxivPlanar.measurement_identity,
        `Paper.ArxivPlanar.event_determinant,
        `Paper.ArxivPlanar.overlap_determinant,
        `Paper.ArxivPlanar.weight_eq_one]
    checkPath env `Paper.ArxivDefect.fourth_root_hole
      #[`Paper.ArxivDefect.hole,
        `Paper.ArxivJoint.joint,
        `Paper.ArxivJoint.physical_joint,
        `Paper.ArxivPlanar.all_sizes,
        `Paper.ArxivPlanar.physical_cover,
        `Paper.ArxivPlanar.measured_cover,
        `Paper.ArxivBoundaryMark.marked,
        `Paper.RouteDual.planar,
        `Paper.ReviewWhole.union_bound,
        `Paper.ReviewWhole.two_terms,
        `Paper.ReviewWhole.near_bound,
        `Paper.ReviewWhole.large_bound]
    checkPath env `Paper.ArxivDefect.enlarged
      #[`Paper.ArxivJoint.enlarged_width,
        `Paper.ArxivJoint.physical_joint,
        `Paper.ArxivJoint.count_cost]
    checkPath env `Paper.ArxivDefect.enlarged_hole
      #[`Paper.ArxivJoint.enlarged_width,
        `Paper.ArxivDefect.hole,
        `Paper.ArxivJoint.joint,
        `Paper.ArxivPlanar.all_sizes]
    checkPath env `Paper.ArxivFigure.defect
      #[`Paper.ArxivFigure.admissible,
        `Paper.ArxivConsistency.site_masks,
        `Paper.ArxivDefect.fourth_root_joint,
        `Paper.Methods.cells_ceil]
    checkPath env `Paper.ArxivPlanar.physical_chain
      #[`Paper.ArxivJoint.joint,
        `Paper.ArxivPlanar.physical_cover,
        `Paper.ReviewWhole.large_bound,
        `Paper.ReviewWhole.near_bound]

private def checkArxivFull (env : Environment) : IO Unit := do
    checkPath env `CoreReview.main_results
      #[`CoreReview.compare_threshold,
        `Paper.Article.binary_accuracy,
        `Paper.ArxivFigure.admissible,
        `Paper.OperationalCost.laws,
        `Paper.OperationalCost.run_simulates]
    checkPath env `CoreReview.both_bounds
      #[`Paper.LiteralScale.uniform_scale,
        `Paper.Article.average_of_scale]
    checkPath env `CoreReview.single_qubit
      #[`CoreReview.loss_identity,
        `Paper.CycleCircuit.uniform_special_prior_loss,
        `Paper.Sampler.sumOut_residualTable]
    checkPath env `Paper.ArxivResults.complete
      #[`Paper.NewDepth.uniform_scale,
        `Paper.NewBounds.of_scale,
        `Paper.NewSampler.of_binary,
        `Paper.NewBranch.monomial_of_binary,
        `Paper.Article.constant_of_oracle,
        `Paper.NewFixed.confidence_of_mean,
        `Paper.NewChannel.of_scale,
        `Paper.NewObservable.physical_of_sampling,
        `Paper.NewObservable.of_simulations,
        `Paper.UniformAccuracy.of_scale]
    checkPath env `Paper.NewBasic.theorem_one
      #[`Paper.NewBasic.basic_of_binary,
        `Paper.NewBasic.actual_of_binary,
        `Paper.Article.binary_accuracy,
        `Paper.CyclePrecision.rate_of_sufficient,
        `Paper.OperationalCost.laws,
        `Paper.OperationalCost.run_simulates]
    checkPath env `Paper.NewSampler.fixed
      #[`Paper.NewSampler.shared,
        `Paper.NewSampler.of_binary,
        `Paper.NewLogScale.sufficient_fixed,
        `Paper.NewLogScale.fixed,
        `Paper.NewBasic.actual_of_binary]
    checkPath env `Paper.NewLogScale.uniform_sufficient_iff
      #[`Paper.NewLogScale.rate_counterexample,
        `Paper.NewLogScale.sufficient_iff,
        `Paper.NewLogScale.uniform_gap,
        `Paper.NewLogScale.sufficient_capped]
    checkPath env `Paper.UniformAccuracy.theorem_two
      #[`Paper.NewDepth.uniform_scale,
        `Paper.UniformAccuracy.of_scale,
        `Paper.UniformAccuracy.run_time,
        `Paper.UniformAccuracy.direct_law,
        `Paper.UniformAccuracy.blend_law,
        `Paper.NewMain.prefix_low,
        `Paper.NewMain.prefix_high,
        `Paper.NewMain.choose_cutoff,
        `Paper.NewLogScale.sufficient_capped,
        `Paper.NewBasic.actual_of_binary,
        `Paper.UniformAccuracy.blend_mean,
        `Paper.NewLogScale.extra_run,
        `Paper.NewLogScale.extra_mean,
        `Paper.NewSquareTicket.law,
        `Paper.NewSampler.warm_quarter,
        `Paper.NewBlend.mean_gap,
        `Paper.NewSquareTicket.polynomial,
        `Paper.NewBasic.every_tape]
    checkPath env `Paper.NewBounds.joint
      #[`Paper.NewDepth.uniform_scale,
        `Paper.NewBounds.of_average,
        `Paper.NewBounds.completion,
        `Paper.ReviewIterate.Rate.cubic,
        `Paper.GroupAssembly.fillTV_le]
    checkPath env `Paper.NewSampler.witness
      #[`Paper.NewSampler.realize,
        `Paper.NewSampler.rounded_mean,
        `Paper.AccuracyInput.representable,
        `Paper.CyclePrecision.Service.exists_regular]
    checkPath env `Paper.NewBranch.polynomial_time
      #[`Paper.NewBranch.monomial_of_binary,
        `Paper.NewBranch.finite_time,
        `Paper.NewBranch.mean,
        `Paper.NewBranch.inhabited_inputs,
        `Paper.NewBranch.sample_extend,
        `Paper.NewBasic.resources]
    checkPath env `Paper.NewCost.physical
      #[`Paper.NewCost.every_kept,
        `Paper.NewCost.keep_accuracy,
        `Paper.NewCost.keep_law,
        `Paper.NewCost.keep_simulates,
        `Paper.OperationalCost.keepCore_simulates,
        `Paper.ReviewTensor.retained_budget,
        `Paper.OperationalCost.service_bound,
        `Paper.NewCost.charge,
        `Paper.NewCost.strip,
        `Paper.RouteCostModel.supplied_law]
    checkPath env `Paper.NewBand.basic
      #[`Paper.NewBand.sweep,
        `Paper.NewBand.hybrid,
        `Paper.NewSingle.whole_bound,
        `Paper.ArxivDefect.fourth_root_hole]
    checkPath env `Paper.NewBand.sharp
      #[`Paper.NewBand.leaf,
        `Paper.NewBand.weighted]
    checkPath env `Paper.NewChannel.corollary
      #[`Paper.NewChannel.readout,
        `Paper.NewChannel.inverse_power,
        `Paper.NewChannel.subexponential,
        `Paper.NewChannel.threshold_limit,
        `Paper.NewChannel.ideal_of_scale,
        `Paper.NewChannel.request_of_scale,
        `Paper.ReviewBlockorder.admissible,
        `Paper.ReviewBlockorder.output_count,
        `Paper.LiteralScale.uniform_scale]
    checkPath env `Paper.NewFixed.confidence
      #[`Paper.NewFixed.mean,
        `Paper.NewFixed.sampling_of_mean,
        `Paper.NewFixed.confidence_of_mean,
        `Paper.NewFixed.success,
        `Paper.NewFixed.markov]
    checkPath env `Paper.NewObservable.physical
      #[`Paper.NewObservable.physical_of_sampling,
        `Paper.NewObservable.joint,
        `Paper.NewObservable.sampling_of_simulations,
        `Paper.NewObservable.estimating_of_simulations,
        `Paper.NewObservable.traceError_action,
        `Paper.ReviewBlockorder.cptp_iff,
        `Paper.Article.service_trace,
        `Paper.ArticleEvaluator.estimation]
    checkPath env `Paper.NewUniform.proposition
      #[`Paper.AllToAll.uniform_sampling_log,
        `Paper.AllToAll.mean_tv_chain,
        `Paper.OperationalUniform.fixed_transfer,
        `Paper.OperationalUniform.noisy_transfer]
    checkPath env `Paper.NewDepth.ending_scale
      #[`Paper.NewDepth.uniform_scale,
        `Paper.NewDepth.geometry,
        `Paper.LiteralScale.of_pairs,
        `Paper.LiteralScale.sharp_pair,
        `Paper.NewDepth.covers_bands]
    checkPath env `Paper.NewShell.physical_path
      #[`Paper.NewShell.endpoint_active,
        `Paper.NewShell.crossings,
        `Paper.NewShell.clearance,
        `Paper.DepthGeometry.all_shells_on_path,
        `Paper.ShellTransfer.siteCell_touch]
    checkPath env `Paper.NewContour.integral
      #[`Paper.NewContour.extra,
        `Paper.NewContour.normalized,
        `Paper.NewContour.linear_log]
    checkPath env `Paper.NewCost.every_tape
      #[`Paper.NewCost.supplied_cost,
        `Paper.NewCost.printed_le]

private def checkRelease (env : Environment) : IO Unit := do
    checkPath env `Paper.NewSampler.fixed_direct
      #[`Paper.NewSampler.shared,
        `Paper.NewLogScale.sufficient_fixed,
        `Paper.NewBasic.resources,
        `Paper.NewSampler.draw_measurable]
    checkPath env `Paper.NewObservable.joint
      #[`Paper.Article.sampling,
        `Paper.NewObservable.sampling_of_simulations,
        `Paper.NewObservable.binary_mono,
        `Paper.NewObservable.estimating_of_simulations]
    checkPath env `Paper.NewBounds.shared
      #[`Paper.NewDepth.uniform_scale,
        `Paper.CyclePrecision.simulation_with_constants,
        `Paper.Article.constant_of_oracle,
        `Paper.NewBounds.of_scale]
    checkPath env `Paper.NewSampler.uniform
      #[`Paper.NewSampler.shared,
        `Paper.NewSampler.of_binary,
        `Paper.NewBasic.actual_of_binary]
    checkPath env `Paper.ArxivLocalInterface.measurement_exchange
      #[`Paper.ReviewBandchain.exchange_record,
        `Paper.ArxivLocalInterface.physical_moments]
    checkPath env `Paper.ReviewS8squareCyclic.fourth_root_family
      #[`Paper.ReviewS8squareCyclic.quarter_sized,
        `Paper.ReviewSlideCyclic.Setup.physical_mass,
        `Paper.ReviewS8squareCyclic.sharp_amplitude]
    checkPath env `Paper.ReviewSlideCyclic.terminal_disintegration
      #[`Paper.ShellCut.disintegration,
        `Paper.CircuitDisintegration.measurePreserving_circuitHaar_equiv]
    checkPath env `Paper.ReviewSlideCyclic.Setup.restricted_comparison
      #[`Paper.ShellCut.restricted_bound,
        `Paper.ShellCut.Cut.inputCoeff_bound,
        `Paper.ReviewSlideCyclic.Setup.survivor]
    checkPath env `Paper.ReviewSlideCyclic.Setup.midpoint
      #[`Paper.ReviewSlide.Box.scheduledMidpoint_estimate,
        `Paper.ReviewSlideCyclic.Setup.cyclic,
        `Paper.ReviewSlide.Box.scheduledSupport_region]
    checkPath env `Paper.ArxivLocalInterface.constrained_mass
      #[`Paper.ReviewSlide.Box.scheduledRestricted_exact,
        `Paper.ArxivLocalInterface.path_cost,
        `Paper.ReviewSlide.Coins.normalized]
    checkPath env `Paper.ArxivPattern.joint_pattern
      #[`Paper.ArxivPattern.joint_eq,
        `Paper.RouteRectangles.physical_product]
    checkPath env `Paper.ArxivPlanar.planar_pair
      #[`Paper.ArxivPlanar.path_linked,
        `Paper.ArxivPlanar.marks_pair,
        `Paper.ArxivPlanar.planar]
    checkPath env `Paper.RoutePrior.uniform_product_loss
      #[`Paper.RoutePrior.sphere_rate,
        `Paper.RoutePrior.integral_F,
        `Paper.RoutePrior.compact_prior_loss]
    checkPath env `Paper.NewChannel.readout
      #[`Paper.LiteralScale.uniform_scale,
        `Paper.NewChannel.of_scale,
        `Paper.OracleInput.width_constant]
    checkPath env `Paper.NewFixed.sampling
      #[`Paper.NewFixed.mean,
        `Paper.NewFixed.mean_of_scale,
        `Paper.NewFixed.sampling_of_mean]
    checkPath env `Paper.ReleaseRates.test_iff
      #[`Paper.NewLogScale.sufficient_iff,
        `Paper.ReleaseRates.surplus,
        `Paper.RouteQuantifiers.log_size_atTop]
    checkPath env `Paper.ReleaseRates.abstract_rates
      #[`Paper.ArxivResults.complete,
        `Paper.ReleaseRates.inverse,
        `Paper.ReleaseRates.fixed,
        `Paper.ReleaseRates.power_price,
        `Paper.ReleaseRates.surplus,
        `Paper.ReleaseRates.of_finite,
        `Paper.ReleaseRates.measurable,
        `Paper.ReleaseRates.of_mean,
        `Paper.NewBranch.monomial_of_binary]
    checkPath env `Paper.ReleaseUniform.exact_run
      #[`Paper.NewBranch.sample_eq,
        `Paper.ReleaseUniform.blend_table,
        `Paper.ReleaseUniform.ticket_table]
    checkPath env `Paper.ReleaseUniform.theorem_two
      #[`Paper.ArxivResults.complete,
        `Paper.ReleaseUniform.of_results,
        `Paper.ReleaseUniform.accuracy,
        `Paper.ReleaseUniform.finite_control,
        `Paper.ReleaseUniform.plan_congr,
        `Paper.ReleaseUniform.scan_congr,
        `Paper.ReleaseUniform.inputs_exist,
        `Paper.ReleaseUniform.two_tables,
        `Paper.ReleaseUniform.risk,
        `Paper.ReleaseUniform.output,
        `Paper.ReleaseUniform.polynomial,
        `Paper.ReleaseUniform.charge,
        `Paper.UniformAccuracy.blend_time,
        `Paper.NewBranch.finite_time]
    checkPath env `Paper.ReleaseUniform.risk
      #[`Paper.ReleaseUniform.selected_regular,
        `Paper.ReleaseUniform.selected_model,
        `Paper.ReleaseUniform.output,
        `Paper.ReleaseUniform.measurable_run,
        `Paper.ReleaseRates.of_mean,
        `Paper.NewBlend.measurable_empirical]
    checkPath env `Paper.ReleaseUniform.two_tables
      #[`Paper.ReleaseUniform.cap,
        `Paper.NewBasic.request_for_bracket,
        `Paper.NewBasic.resources,
        `Paper.OracleInput.noise_request]
    checkPath env `Paper.ReleaseRows.sweep
      #[`Paper.NewBand.whole,
        `Paper.ArxivDefect.fourth_root_hole,
        `Paper.ReleaseRows.of_tilings,
        `Paper.ReleaseRows.window_error]
    checkPath env `Paper.ReleaseRows.sweep_550
      #[`Paper.NewDepth.geometry,
        `Paper.ReleaseRows.whole_of_sharp,
        `Paper.NewSingle.whole_grid,
        `Paper.ReleaseRows.of_tilings,
        `Paper.ReleaseRows.uniform,
        `Paper.ReleaseRows.early_error,
        `Paper.ReleaseRows.window_error,
        `Paper.ReleaseRows.late_count,
        `Paper.ReleaseRows.pointwise,
        `Paper.ReleaseRows.selected_law,
        `Paper.ReleaseRows.conditional_flags,
        `Paper.ReleaseRows.slice_flags,
        `Paper.ReleaseRows.retention_mass,
        `Paper.ReleaseRows.average,
        `Paper.NewBand.parameters,
        `Paper.NewBand.selected_bound,
        `Paper.NewMethods.sweep]
    checkPath env `Paper.ReleaseRows.flag_error
      #[`Paper.ReleaseRows.weighted_error,
        `Paper.ReleaseRows.selection,
        `Paper.RouteReveal.first_lost,
        `Paper.ReleaseRows.iteration,
        `Paper.ReleaseRows.selected_law,
        `Paper.MaskAverage.restrict_uniform,
        `Paper.Sampler.residual_monotone]
    checkPath env `Paper.ReleaseRows.binomial
      #[`Paper.ReleaseRows.count_test,
        `Paper.ReleaseRows.conditional_rows,
        `Paper.ReleaseRows.joint_flags,
        `Paper.ReleaseRows.observation_iff,
        `Paper.ReleaseRows.complete_iff,
        `Paper.BandFlags.maskWeightOn_flags,
        `Paper.MaskAverage.successful_rows]
    checkPath env `Paper.ReleaseRows.mean_order
      #[`Paper.ReleaseRows.late_count,
        `Paper.ReleaseRows.band_subset,
        `Paper.ReleaseRows.mean,
        `Paper.NewCost.mean_lower,
        `Paper.NewCost.mean_upper]
    checkPath env `Paper.ReleaseRows.early_zero
      #[`Paper.ReleaseRows.no_rows,
        `Paper.ReleaseRows.mean]
    checkPath env `Paper.ReleaseRows.capped_moment
      #[`Paper.ReleaseRows.count_test,
        `Paper.NewCost.cap]
    checkPath env `Paper.ReleaseRows.Band.complete
      #[`Paper.ReleaseRows.Band.rows_eq,
        `Paper.ReleaseRows.Band.old_eq,
        `Paper.ReleaseRows.complete_iff]
    checkPath env `Paper.ReleaseRows.Band.cap_mean
      #[`Paper.ReleaseRows.Band.rows_eq,
        `Paper.ReleaseRows.Band.row_law,
        `Paper.ReleaseRows.slice_flags,
        `Paper.LiteralScale.row_count,
        `Paper.LiteralScale.row_law,
        `BandAudit.capMean]
    checkPath env `Paper.ReleasePatch.Report.report_mean
      #[`Paper.ProtocolWeight.Coupled.xeb_mean,
        `Paper.ProtocolWeight.Coupled.iid_product,
        `Paper.ProtocolWeight.Coupled.record_bits,
        `Paper.ReleasePatch.Report.sampled_product,
        `Paper.ProtocolWeight.patch_atCut,
        `Paper.Empirical.xeb_iid]
    checkPath env `Paper.ReleasePatch.Report.transfer
      #[`Paper.ReleasePatch.Report.report_mean,
        `Paper.ProtocolWeight.Coupled.tv_mean,
        `Paper.ReleasePatch.averaged_laws,
        `Paper.Empirical.Patch.estimate_mask,
        `Paper.ReleasePatch.external_comparison,
        `Paper.ReleasePatch.expected_scores,
        `Paper.ReleasePatch.scores_change,
        `Paper.ReleasePatch.iid_change,
        `Paper.ReleasePatch.mean_tv,
        `FinalLayer.tv_mix]
    checkPath env `Paper.ReleasePatch.disjoint_records
      #[`Paper.ReleasePatch.reset_mixture,
        `Paper.ReleasePatch.reset,
        `Paper.ReleasePatch.point_tv,
        `Paper.ReleasePatch.iid_point,
        `Paper.ReleasePatch.product_score,
        `Paper.ReleasePatch.program_prob,
        `Paper.ProtocolWeight.patch_assemble,
        `Paper.Empirical.Patch.target_eq,
        `Paper.Empirical.Patch.conditional_mean]
    checkPath env `Paper.ReleasePatch.reported_curve
      #[`Paper.ReleasePatch.product_score,
        `Paper.ReleasePatch.patch_score,
        `Paper.ReleasePatch.program_prob,
        `Paper.Empirical.Fit.log_fit]
    checkPath env `Paper.ReleasePatch.Deletion.removed_gate
      #[`Paper.ReleasePatch.Deletion.full_tv,
        `Paper.ReleasePatch.Deletion.forward,
        `Paper.ReleasePatch.Deletion.reverse,
        `Paper.ReleasePatch.Deletion.cut_law,
        `Paper.ReleasePatch.deterministic,
        `Paper.ReleasePatch.deterministic_proposal,
        `Paper.ReleasePatch.no_discard,
        `Paper.Sampler.marginalOn_mul_condBitOn]
    checkPath env `Paper.ReleaseClifford.Grid.unbiased
      #[`Paper.ReleaseClifford.signed_confidence,
        `Paper.RouteClifford.signed_batch]
    checkPath env `Paper.ReleaseClifford.Grid.physical_scan
      #[`Paper.ReleaseClifford.lower_tail,
        `Paper.ReleaseClifford.cover,
        `Paper.NewResources.admissible,
        `Paper.ReviewIterate.Crossing.locate,
        `Paper.RouteClifford.signed_batch]
    checkPath env `Paper.ReleaseClifford.Grid.bound_scan
      #[`Paper.ReleaseClifford.signed_estimate,
        `Paper.ReleaseClifford.two_sided,
        `Paper.RouteClifford.hits_card]
    checkPath env `Paper.ReleaseClifford.Grid.underestimate_iff
      #[`Paper.ReleaseClifford.signed_zero,
        `Paper.ReleaseClifford.chance_zero]
    checkPath env `Paper.ReleaseClifford.Grid.zero_scan
      #[`Paper.ReleaseClifford.signed_zero,
        `Paper.ReleaseClifford.cover]
    checkPath env `Paper.ReleaseClifford.Bulk.interpolated
      #[`Paper.ReleaseClifford.Bulk.geometric,
        `Paper.Empirical.Cuts.parity_interpolate_four,
        `Paper.Empirical.Cuts.parity_interpolate_six]
    checkPath env `Paper.ReleaseClifford.Bulk.arithmetic_ratio
      #[`Paper.ReleaseClifford.Bulk.four_arithmetic,
        `Paper.ReleaseClifford.Bulk.eight_arithmetic,
        `Paper.ReleaseClifford.Bulk.six_pair,
        `Paper.NewResources.eight,
        `Paper.RouteStatistics.example_ratio]
    checkPath env `Paper.ReleaseMixing.conditional_law
      #[`Paper.AllToAll.Perfect.insert,
        `Paper.AllToAll.Perfect.remove,
        `Paper.AllToAll.pairings_nonempty]
    checkPath env `Paper.ReleaseMixing.prefix_exists
      #[`Paper.AllToAll.prefixCount_step,
        `Paper.AllToAll.smaller_preserved,
        `Paper.AllToAll.reveal_count]
    checkPath env `Paper.ReleaseMixing.conditional_crossing
      #[`Paper.ReleaseMixing.conditional_law,
        `Paper.AllToAll.crossing_probability,
        `Paper.AllToAll.crossing_conditional]
    checkPath env `Paper.ReleaseCorollary.product
      #[`Paper.Article.sampling,
        `Paper.EffectSampler.with_constants,
        `Paper.Article.service_product,
        `Paper.EffectSampler.Service.polynomial,
        `Paper.AccuracyInput.budget,
        `Paper.NewObservable.triple_spec,
        `Paper.NewObservable.given_action,
        `Paper.NewObservable.traceError_action,
        `Paper.ArticleEvaluator.estimation,
        `Paper.NewObservable.evaluated,
        `Paper.NewObservable.bound_of_budget,
        `Paper.ObservableCost.repetitions_ceil_le]
    checkPath env `Paper.ReleaseCorollary.nonunital
      #[`Paper.ReleaseCorollary.product,
        `Paper.ReleaseCorollary.eventually_uniform,
        `Paper.ReleaseCorollary.lower_minimum,
        `Paper.ReleaseCorollary.lower_local,
        `Paper.RouteNonunital.basis_bound,
        `Paper.NewObservable.localRate_action,
        `Paper.NewChannel.threshold_limit]
    checkPath env `Paper.ReleaseCorollary.seed_size
      #[`Paper.ReleaseCorollary.seedBits,
        `Paper.OracleInput.seed_size]
    checkPath env `Paper.ReleaseCorollary.inverse_power
      #[`Paper.ReleaseCorollary.nonunital,
        `Paper.ReleaseCorollary.resources,
        `Paper.ReviewS8square.resource_bound,
        `Paper.OracleInput.randomBits_polynomial,
        `Paper.RouteNonunital.log_inverse_power]
    checkPath env `Paper.ReleaseCost.arithmetic_logarithmic
      #[`Paper.CycleColumns.exactWork_bound,
        `Paper.TensorChain.dim_pow,
        `Paper.TensorChain.height_le,
        `Paper.TensorChain.height_le_L]
    checkPath env `Paper.ReleaseCost.retained_time
      #[`Paper.NewCost.keep_simulates,
        `Paper.CyclePrecision.stage_and_retain,
        `Paper.OracleInput.base_polynomial,
        `Paper.ReleaseCost.clipped_exponent]
    checkPath env `Paper.ReleaseCost.printed_retained
      #[`Paper.ReleaseCost.retained_logarithmic,
        `Paper.ReleaseCost.retained_time,
        `Paper.OracleInput.request_linear,
        `Paper.NewCost.keep_accuracy,
        `Paper.AdaptiveWindow.full_history]
    checkPath env `Paper.ReleaseMethods.observed
      #[`Paper.ReleaseMethods.branch,
        `Paper.BandChain.reads_update,
        `Paper.Methods.signed_bit,
        `Paper.Sampler.marginalOn_mul_condBitOn,
        `Paper.CycleCircuit.Reveal.numerator]
    checkPath env `Paper.ReleaseMethods.records
      #[`Paper.ReleaseMethods.absolute,
        `Paper.ReleaseMethods.branch,
        `Paper.ArxivReveal.reveal_records,
        `Paper.ArxivReveal.positive_records,
        `Paper.CycleCircuit.Reveal.averageCov_eq_delta,
        `Paper.CycleCircuit.Reveal.covariance_bit]
    checkPath env `Paper.ReleaseMethods.identity_branch
      #[`Paper.ReleaseMethods.branch,
        `Paper.SquareFar.Scheduled.identity_probability,
        `Paper.SquareFar.Scheduled.identity_state,
        `Paper.Circuit.applyGate_one]
    checkPath env `Paper.ReleaseEncoding.complete
      #[`Paper.ArxivResults.complete,
        `Paper.ReleaseRates.both,
        `Paper.ReleaseUniform.of_results,
        `Paper.ReleaseEncoding.of_program,
        `Paper.ReleaseEncoding.count_card,
        `Paper.ReleaseEncoding.alphabet,
        `Paper.ReleaseEncoding.total,
        `Paper.ReleaseEncoding.table_length,
        `Paper.ReleaseEncoding.scan_length,
        `Paper.ReleaseEncoding.load_valid,
        `Paper.ReleaseEncoding.exists_codes,
        `Paper.ReleaseEncoding.roundtrip,
        `Paper.NewBranch.pack_accept,
        `Paper.NewBranch.signed_bits]
    checkPath env `Paper.ReleaseEncoding.finite_bit
      #[`Paper.ReleaseUniform.theorem_two,
        `Paper.ReleaseEncoding.of_program,
        `Paper.ReleaseUniform.polynomial,
        `Paper.ReleaseEncoding.load_data,
        `Paper.ReleaseUniform.risk,
        `Paper.ReleaseRates.of_mean]
    checkPath env `Paper.ReleaseEncoding.all_bits
      #[`Paper.ReleaseEncoding.count,
        `Paper.ReleaseEncoding.sample,
        `Paper.ReleaseUniform.cells,
        `Paper.AccuracyInput.bump_spec,
        `Paper.NewMain.prefix_cost,
        `Paper.RouteCostModel.full_charge,
        `Paper.OperationalCost.load_eq,
        `Paper.NewSquareTicket.run,
        `Paper.UniformAccuracy.blend]
    checkPath env `Paper.ReleaseEncoding.tariff
      #[`Paper.ReleaseEncoding.auxiliaryBill,
        `Paper.NewBranch.same_sample,
        `Paper.NewBranch.word_charge,
        `Paper.RouteCostModel.gate_charge,
        `Paper.RouteCostModel.call_count,
        `Paper.OperationalCost.load_eq]
    checkPath env `Paper.ReleaseEncoding.Sampling.charges
      #[`Paper.ReleaseEncoding.all_bits,
        `Paper.ReleaseEncoding.Sampling,
        `Paper.ReleaseUniform.finite_control,
        `Paper.ReleaseUniform.prepare,
        `Paper.ReleaseEncoding.Sound]
    checkPath env `Paper.ReleaseRectangular.square
      #[`Paper.ReleaseRectangular.peak_eq,
        `Paper.Empirical.Cuts.width_eq,
        `Paper.ReleaseRectangular.counts,
        `Paper.ReleaseRectangular.rows_zero]
    checkPath env `Paper.ReleaseRectangular.plotted
      #[`Paper.ReleaseRectangular.mean_exponent,
        `Paper.ReleaseRectangular.widths,
        `Paper.ReleaseRectangular.pair,
        `Paper.ReleaseRectangular.parity,
        `Paper.ReleaseRectangular.paired,
        `Paper.Empirical.Cuts.pair_span,
        `Paper.ReleaseRectangular.peak_eq,
        `Paper.ReleaseRectangular.rows_sub,
        `Paper.ReleaseClifford.Bulk.geometric]
    checkPath env `Paper.ReleaseRectangular.domain_iff
      #[`Paper.ReleaseRectangular.domain,
        `Paper.ReviewIterate.Windows.checked,
        `Paper.ReviewIterate.Windows.specification,
        `Paper.RouteStatistics.envelope]
    checkPath env `Paper.ReleaseRectangular.wide_count
      #[`Paper.ReviewIterate.Windows.coverage]
    checkPath env `Paper.ReleaseRectangular.comparison
      #[`Paper.ReleaseRectangular.sum_rows,
        `Paper.ReleaseRectangular.site_peak,
        `Paper.ReleaseRectangular.peak_eq,
        `Paper.ReleaseRectangular.counts]
    checkPath env `Paper.ReleaseEvaluation.evaluate_eq
      #[`Paper.ReleaseEvaluation.direct_eq,
        `Paper.ReleaseEvaluation.auxiliary_eq,
        `Paper.ReleaseEvaluation.core_eq,
        `Paper.ReleaseEvaluation.machine_eq,
        `Paper.TensorCost.bitMask_eq,
        `Paper.TensorCost.bitFinish_eq,
        `Paper.TensorCost.Bit.lt_spec,
        `Paper.TensorCost.Bit.le_spec]
    checkPath env `Paper.ReleaseScale.draw_eq
      #[`Paper.ReleaseScale.tickets_eq,
        `Paper.ReleaseScale.numerator_eq,
        `Paper.ReleaseScale.state_eq,
        `Paper.ReleaseScale.advance_eq,
        `Paper.ReleaseScale.multiply,
        `Paper.ReleaseScale.square_eq]
    checkPath env `Paper.ReleaseSparse.simulate_eq
      #[`Paper.ReleaseSparse.prefix_eq,
        `Paper.ReleaseSparse.choose_eq,
        `Paper.ReleaseSparse.weight_eq,
        `Paper.ReleaseSparse.step_eq,
        `Paper.ReleaseScale.draw_eq,
        `Paper.OracleInput.lookup_write]
    checkPath env `Paper.ReleaseReference.draw_eq
      #[`Paper.ReleaseReference.table_eq,
        `Paper.ReleaseReference.pair_eq,
        `Paper.ReleaseReference.direct,
        `Paper.ReleaseReference.auxiliary,
        `Paper.NewSquareTicket.ticket_spec,
        `Paper.CycleColumns.bitFromInput_eq,
        `Paper.NewBranch.pack_accept,
        `Paper.NewBranch.extend_model,
        `Paper.OperationalCost.run_simulates,
        `Paper.ReleaseSparse.simulate_eq]
    checkPath env `Paper.ReleaseExamples.draw
      #[`Paper.ReleaseReference.draw_eq,
        `Paper.ReleaseExamples.sound,
        `Paper.ReleaseExamples.accurate,
        `Paper.ReleaseExamples.component,
        `Paper.ReleaseExamples.code_eq,
        `Paper.ReleaseExamples.encoded,
        `Paper.ReleaseEncoding.roundtrip]

    checkPath env `Paper.ReleaseMaskCharge.comparison_cost
      #[`Paper.ReleaseMaskCharge.flags, `Paper.ReleaseMaskCharge.fill,
        `Paper.TensorCost.Bit.lt_spec, `Paper.TensorCost.Bit.le_spec,
        `Paper.TensorCost.bitMask_eq, `Paper.TensorCost.bitFinish_eq]
    checkPath env `Paper.ReleaseMaskCharge.machine_le
      #[`Paper.ReleaseMaskCharge.comparison_cost, `Paper.ReleaseMaskCharge.reserve,
        `Paper.OracleInput.maskCost, `Paper.OperationalCost.machine]
    checkPath env `Paper.ReleaseMaskCharge.evaluate_le
      #[`Paper.ReleaseMaskCharge.direct_le, `Paper.ReleaseMaskCharge.auxiliary_le,
        `Paper.ReleaseMaskCharge.machine_le, `Paper.ReleaseEncoding.load_valid,
        `Paper.OracleInput.threshold_spec, `Paper.NewBasicTicket.g_le]
    checkPath env `Paper.ReleaseMaskCharge.certified
      #[`Paper.ReleaseMaskCharge.evaluate_le, `Paper.ReleaseEncoding.Sampling.charges,
        `Paper.ReleaseEncoding.all_bits, `Paper.LabelWords.empirical]
    checkPath env `Paper.ReleasePauliSpectrum.multiplicities
      #[`Paper.ReleasePauliSpectrum.spectrum, `Paper.ReleasePauliSpectrum.characteristic,
        `Paper.ReviewSlide.Pauli.physical_orbit, `FinalLayer.pauli2_orbit]
    checkPath env `Paper.ReleaseHalf.gate_eq
      #[`Paper.ReleaseHalf.rounded_eq, `Paper.ReleaseHalf.one_extra,
        `Paper.OracleInput.quantize, `Paper.OracleInput.nearest]
    checkPath env `Paper.ReleaseInterference.draw
      #[`Paper.ReleaseReference.draw_eq, `Paper.ReleaseHalf.gate_eq,
        `Paper.ReleaseInterference.sound, `Paper.ReleaseInterference.accurate,
        `Paper.ReleaseInterference.component, `Paper.ReleaseInterference.pair_entry,
        `Paper.ReleaseInterference.determinant, `Paper.Empirical.Binary.Generator.H,
        `Paper.ReleaseEncoding.roundtrip]

    checkPath env `Paper.ReleaseReaderCharge.wire_cost
      #[`Paper.TensorCost.bitRead_cost, `Paper.TensorCost.bitDigit_spec,
        `Paper.TensorCost.Bit.divMod_spec, `Paper.TensorChain.probeWire_cost,
        `Paper.TensorChain.probeWire_value, `Paper.TensorCost.bitWire_refines]
    checkPath env `Paper.ReleaseReaderCharge.gate_cost
      #[`Paper.TensorCost.bitRead_cost, `Paper.ReleaseReaderCharge.endpoints,
        `Paper.TensorCost.bitAdjacent, `Paper.TensorCost.Bit.gstar, `Paper.TensorCost.Bit.gmul]
    checkPath env `Paper.ReleaseReaderCharge.kernel_cost
      #[`Paper.ReleaseReaderCharge.wire_cost, `Paper.ReleaseReaderCharge.gate_cost,
        `Paper.ReleaseReaderCharge.filter_cost, `Paper.TensorChain.filterPass_spec,
        `Paper.TensorChain.getLayer_spec, `Paper.TensorCost.bitProd]
    checkPath env `Paper.ReleaseReaderCharge.event_cost
      #[`Paper.ReleaseReaderCharge.selected_cost, `Paper.ReleaseReaderCharge.kernel_cost,
        `Paper.TensorCost.reader_sizes, `Paper.CycleColumns.binary_query,
        `Paper.OperationalCost.event_eq, `Paper.OperationalCost.event_simulates]

/-- Focused inspection of the arXiv additions already on the search path.
It neither builds modules nor replays their proofs. -/
private def arxivObjects : IO Unit := do
  let env ← importModules #[{module := `Paper}] {}
  let mut roots := #[]
  let mut helpers := #[]
  let mut mods := 0
  let mut thms := 0
  for (mod, data) in (env.header.moduleNames.zip env.header.moduleData).filter
      (fun pair => project pair.1) do
    if mod.toString.startsWith "Paper.New" || mod.toString.startsWith "Paper.Release" ||
        #[`Paper.CoreReview, `Paper.ArxivResults, `Paper.UniformOverlap, `Paper.UniformProgram,
          `Paper.UniformAccuracy].contains mod then
      mods := mods + 1
      for ci in data.constants do
        if let .axiomInfo ax := ci then
          unless compilerAxiom data ax do
            throw <| IO.userError s!"Project axiom: {ci.name}"
        if ci.isUnsafe || ci.isPartial then
          helpers := helpers.push ci.name
          continue
        if let .thmInfo _ := ci then thms := thms + 1
        roots := roots.push ci.name
  if roots.isEmpty then throw <| IO.userError "Missing arXiv modules"
  IO.println s!"Existing arXiv objects: {mods} modules, {roots.size} safe declarations, {thms} theorem constants"
  let used ← checkedClosure env #[] roots
  for n in helpers do
    if used.contains n then throw <| IO.userError s!"Used unsafe declaration {n}"
  checkArxivFull env
  checkRelease env
  IO.println "Focused checks passed on existing objects. No rebuild or kernel replay."

private def checkRepaired (env : Environment) : IO Unit := do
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

/-- The ee08158 column sampler has its own circuit schedule. Check all its
original dependency paths, sharing the four repaired paths above. -/
private def checkSeeded (env : Environment) : IO Unit := do
    checkPath env `Paper.Seeded.MainTheorems.concrete_theorem1_retained
      #[`Paper.Seeded.LocalEstimateConcrete.concrete_two_point_estimate,
        `Paper.FixedInterfaces.strict_sampling_of_regions, `Paper.Seeded.Sampler.hybridDist_prefixChange,
        `Paper.Seeded.MainTheorems.step_error_strictRegionalSite, `Paper.Seeded.SphereAxis.concreteAxisLaw]
    checkPath env `Paper.Seeded.FixedCount.fixed_count_retained
      #[`Paper.Seeded.AdaptiveWindow.full_history, `Paper.Seeded.MainTheorems.concrete_theorem1_retained,
        `Paper.Seeded.FixedCount.mode_mass]
    checkPath env `Paper.Seeded.MainTheorems.concrete_theorem2_channel
      #[`Paper.Seeded.MainTheorems.concrete_theorem1_retained, `Paper.Seeded.ChannelsConcrete.noisyCircuit_tv_reduction]
    checkPath env `Paper.Seeded.Strip.query_cut_polynomial
      #[`Paper.Seeded.Strip.query_cut, `Paper.Seeded.Strip.query_inside, `Paper.Seeded.Strip.query_sublist,
        `Paper.Seeded.MainTheorems.backward_cone_strip_height, `Paper.Seeded.AdaptiveWindow.strip_factor]
    checkPath env `Paper.Seeded.GatePrecision.estimate_error
      #[`Paper.Seeded.Strip.joint_on_backwardCone, `Paper.Seeded.GatePrecision.amplitude_bounds,
        `Paper.Seeded.GatePrecision.coeff_error, `Paper.Seeded.GatePrecision.gate_count]
    checkPath env `Paper.Seeded.IntegerQuery.output_law
      #[`Paper.Seeded.IntegerQuery.output_iff, `Paper.Seeded.IntegerQuery.draw_kernel,
        `Paper.Seeded.IntegerQuery.run_eq, `Paper.Seeded.IntegerQuery.numerator_eq]
    checkPath env `Paper.Seeded.Consequences.eventual_nonunital
      #[`Paper.Seeded.FinitePrecision.concrete_dyadic_retained, `Paper.Seeded.FinitePrecision.dyadic_channel,
        `Paper.Seeded.MainTheorems.concrete_prediction_bound, `Paper.Seeded.Sampler.WindowRule.law_tv_bound,
        `Paper.Seeded.GatePrecision.estimate_error, `Paper.Seeded.IntegerQuery.output_law,
        `Paper.Seeded.ChannelsConcrete.nonunital_gammaEff_pos, `FinalLayer.transition_precision]
    checkPath env `Paper.Seeded.Consequences.concrete_fixed_count
      #[`Paper.Seeded.FixedCount.mode_mass, `Paper.Seeded.Consequences.maskTV_integrable,
        `Paper.Seeded.IntegerQuery.output_law, `Paper.Seeded.GatePrecision.estimate_error,
        `Paper.Seeded.LocalEstimateConcrete.concrete_two_point_estimate]
    checkPath env `Paper.Seeded.Readout.finite_nonunital
      #[`Paper.Seeded.Readout.mask_tv, `Paper.Seeded.Readout.fill_tv, `Paper.Seeded.Readout.finite_channel,
        `Paper.Seeded.FinitePrecision.dyadic_channel, `Paper.Seeded.GatePrecision.estimate_error,
        `Paper.Seeded.IntegerQuery.output_law, `Paper.Seeded.Consequences.feasible_windows]
    -- ArXiv theorem paths
    checkPath env `Paper.Seeded.SpecialHaar.gateSU_haar
      #[`Paper.Seeded.SpecialHaar.toSpecial_mul,
        `Paper.Seeded.SpecialHaar.measurable_toSpecial]
    checkPath env `Paper.Seeded.SpecialRefined.refined
      #[`Paper.Seeded.SpecialRefined.retained_transfer,
        `Paper.Seeded.SpecialHaar.circuit_preserving,
        `Paper.Seeded.PhaseCircuit.born_eq,
        `Paper.Seeded.TheoremTwo.bounds,
        `Paper.Seeded.BandColumns.condCovOn_max,
        `Paper.Seeded.BandColumns.concrete_two_point_columns,
        `Paper.Seeded.LocalEstimateConcrete.concrete_two_point_estimate,
        `Paper.Seeded.BandChain.rowSampler_residual_bound,
        `Paper.Seeded.BandRow.row_bound,
        `Paper.Seeded.BandReserve.whole_bound,
        `Paper.Seeded.BandReserve.stage_discount,
        `Paper.Seeded.BandIncrement.residual_extend,
        `Paper.Seeded.SingleSiteConcrete.lower_half_mask_coupling,
        `Paper.Seeded.BandMask.block_bound,
        `Paper.Seeded.BandTail.iterate_offset,
        `Paper.Seeded.BandTail.average_offset,
        `Paper.Seeded.BandCorner.corner_sum,
        `Paper.Seeded.BandTail.absorb_window]
    checkPath env `Paper.Seeded.ArxivTwo.depolarizing
      #[`Paper.Seeded.ArxivTwo.channel,
        `Paper.Seeded.PhaseReady.ready,
        `Paper.Seeded.BandChain.rounded_bound,
        `Paper.Seeded.BandMask.block_bound,
        `Paper.Seeded.BandRow.row_bound,
        `Paper.Seeded.BandAggregate.aggregate,
        `Paper.Seeded.SpecialReadout.change_variables,
        `Paper.Seeded.PhaseCircuit.born_eq,
        `Paper.Seeded.SpecialHaar.project_phase,
        `Paper.Seeded.Readout.readout_rounding,
        `Paper.Seeded.IntegerQuery.output_law,
        `Paper.Seeded.GatePrecision.estimate_error,
        `Paper.Seeded.ChannelsConcrete.table1_depolarizing]
    checkPath env `Paper.Seeded.ArxivTwo.constant_count
      #[`Paper.Seeded.BandReadout.mask_first_moment,
        `Paper.Seeded.Consequences.feasible_windows,
        `Paper.Seeded.ArxivTwo.channel_at]
    checkPath env `Paper.Seeded.SpecialMarginal.marginals
      #[`Paper.Seeded.SpecialMarginal.encoded_mean,
        `Paper.Seeded.FixedCount.mode_mass,
        `Paper.Seeded.PhaseReady.ready,
        `Paper.Seeded.IntegerQuery.output_law,
        `Paper.Seeded.SpecialHaar.circuit_preserving]
    checkPath env `Paper.Seeded.SpecialNonunital.inverse_polynomial
      #[`Paper.Seeded.ArxivTwo.channel,
        `Paper.Seeded.ChannelsConcrete.nonunital_gammaEff_pos,
        `Paper.Seeded.Consequences.feasible_windows]
    checkPath env `Paper.Seeded.ProductSampler.sampling
      #[`Paper.Seeded.ProductEffects.hybrid_readout,
        `Paper.Seeded.ProductKernel.expansion,
        `Paper.Seeded.ProductRounding.tv_le,
        `Paper.Seeded.ProductLaw.rounding,
        `Paper.Seeded.SpecialReadout.dominated,
        `Paper.Seeded.PhaseReady.ready]
    checkPath env `Paper.Seeded.ArxivObservable.diagonal
      #[`Paper.Seeded.ProductEffects.post_depolarizing,
        `Paper.Seeded.ProductSampler.sampling_at,
        `Paper.Seeded.ObservableMean.centered_second_moment,
        `Paper.Seeded.ObservableMean.integral_rounded_bound]
    checkPath env `Paper.Seeded.PairedParity.half_error
      #[`Paper.Seeded.PairedParity.product_rank,
        `Paper.Seeded.PairedParity.orthogonal,
        `Paper.Seeded.PairedParity.diagonal_error,
        `Paper.Seeded.WalshRank.frobenius_lower]
    checkPath env `Paper.Seeded.ArxivBounds.both
      #[`Paper.Seeded.SpecialRefined.refined,
        `Paper.Seeded.SpecialRefined.filled_le_retained,
        `Paper.Seeded.ArxivBounds.compare]
    checkPath env `Paper.Seeded.ColumnContract.run_eq
      #[`Paper.Seeded.GateHistory.expansion,
        `Paper.Seeded.GateHistory.amplitude,
        `Paper.Seeded.ColumnContract.run_eq_sum,
        `Paper.Seeded.ColumnContract.regroup,
        `Paper.Seeded.ColumnLocal.local_eq,
        `Paper.Seeded.GateHistory.state_local,
        `Paper.Seeded.ColumnPack.sum_packed,
        `Paper.Seeded.ColumnPack.address_injective,
        `Paper.Seeded.ColumnDP.execute_eq,
        `Paper.Seeded.ColumnDP.message]
    checkPath env `Paper.Seeded.ColumnProfile.profile
      #[`Paper.Seeded.ColumnSweep.setup_covers,
        `Paper.Seeded.ColumnSweep.scan_bound,
        `Paper.Seeded.ColumnSample.resource,
        `Paper.Seeded.ColumnDP.execute_within,
        `Paper.Seeded.ColumnArithmetic.correct,
        `Paper.Seeded.ColumnOracle.gate_bits,
        `Paper.Seeded.ColumnOracle.noise_bits,
        `Paper.Seeded.ColumnPack.query_width,
        `Paper.Seeded.Strip.query_inside,
        `Paper.Seeded.Strip.query_sublist]
    checkPath env `Paper.Seeded.ColumnBitDraw.draw_spec
      #[`Paper.Seeded.ColumnBitDraw.event_spec,
        `Paper.Seeded.ColumnFactorBits.cell_spec,
        `Paper.Seeded.ColumnFactorBits.gate_product_spec,
        `Paper.Seeded.ColumnFactorBits.site_product_spec,
        `Paper.Seeded.ColumnRefine.refine_execute,
        `Paper.Seeded.ColumnArithmetic.mul_spec,
        `Paper.Seeded.ColumnArithmetic.add_spec,
        `Paper.Seeded.ColumnArithmetic.threshold_spec,
        `Paper.Seeded.BinaryCost.times_spec,
        `Paper.Seeded.BinaryCost.minus_spec,
        `Paper.Seeded.BinaryCost.plus_spec,
        `Paper.Seeded.BinaryCost.signed_cost]
    checkPath env `Paper.Seeded.ColumnTime.per_seed
      #[`Paper.Seeded.ColumnTime.oracle_bound,
        `Paper.Seeded.ColumnProgram.execute_spec,
        `Paper.Seeded.ColumnProgram.loadCode_eq,
        `Paper.Seeded.ColumnOracle.round_cost,
        `Paper.Seeded.ColumnBitSweep.run_spec,
        `Paper.Seeded.ColumnBitDraw.draw_spec,
        `Paper.Seeded.ColumnSample.resource,
        `Paper.Seeded.ColumnSweep.step_bound,
        `Paper.Seeded.ColumnSchedule.draw_cost,
        `Paper.Seeded.ColumnDP.execute_ops,
        `Paper.Seeded.ColumnDP.tables_bound,
        `Paper.Seeded.ColumnLocal.products_le]
    checkPath env `Paper.Seeded.ColumnTheorem.mean
      #[`Paper.Seeded.ColumnProgram.law_eq,
        `Paper.Seeded.ColumnAccuracy.accuracy,
        `Paper.Seeded.ColumnAccuracy.pointwise,
        `Paper.Seeded.ColumnNoise.depolarizing,
        `Paper.Seeded.ColumnNoise.mask_error,
        `Paper.Seeded.ColumnOracle.close,
        `Paper.Seeded.ColumnSample.law,
        `Paper.Seeded.ColumnReadout.law,
        `Paper.Seeded.ColumnPrecision.output_law,
        `Paper.Seeded.ColumnContract.run_eq,
        `Paper.Seeded.ColumnPrecision.mass_error,
        `Paper.Seeded.ColumnPrecision.rule_accuracy,
        `Paper.Seeded.SpecialHaar.circuit_preserving]
    checkPath env `Paper.Seeded.ColumnTheorem.polynomial_time
      #[`Paper.Seeded.ColumnMean.ready,
        `Paper.Seeded.TheoremTwo.comparison,
        `Paper.Seeded.BandChain.rounded_bound,
        `Paper.Seeded.ColumnMean.full_bound,
        `Paper.Seeded.ColumnMean.short_bound,
        `Paper.Seeded.ColumnParameters.choose,
        `Paper.Seeded.ColumnParameters.align,
        `Paper.Seeded.ColumnTime.align_rate,
        `Paper.Seeded.ColumnTime.polynomial,
        `Paper.Seeded.ColumnBudget.polynomial,
        `Paper.Seeded.ColumnGrowth.poly_alphabet,
        `Paper.Seeded.AdaptiveWindow.strip_factor,
        `Paper.Seeded.ColumnTime.per_seed,
        `Paper.Seeded.ColumnTheorem.mean,
        `Paper.Seeded.ColumnReadout.seed_count,
        `Paper.Seeded.ColumnOracle.inhabited_inputs]
    checkPath env `Paper.SeededBridge.readout_eq
      #[`Paper.SeededBridge.state_eq,
        `Paper.SeededBridge.edges_eq,
        `Paper.SeededBridge.matching_eq,
        `Paper.ArxivFigure.figure_edges]
    checkPath env `Paper.SeededBridge.inputs_eq
      #[`Paper.SeededBridge.edges_eq,
        `Paper.SeededBridge.ensemble_eq,
        `Paper.SeededBridge.haar_eq,
        `MeasureTheory.Measure.isHaarMeasure_eq_of_isProbabilityMeasure]

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  if args == ["arxiv-only"] then return ← arxivObjects
  let roots := #[`FinalLayer] ++ (if args.contains "Paper" then #[`Paper] else #[]) ++
    (if args.contains "Unconditional" then #[`Unconditional] else #[])
  let env ← importModules (roots.map fun n => { module := n }) {}
  let mut external := #[]
  let mut batches := #[]
  let mut names := #[]
  let mut active := #[]
  let mut thms := 0
  let mut mods := 0
  let mut shared := 0
  let mut seen : Std.HashMap Name ConstantInfo := {}
  let mut unsafeNames := #[]
  for (mod, data) in (env.header.moduleNames.zip env.header.moduleData).filter
      (fun pair => project pair.1) do
    if project mod then
      unless args.contains mod.toString do throw <| IO.userError s!"Unlisted module: {mod}"
      mods := mods + 1
      for i in data.imports do
        unless project i.module || i.runtimeOnly do external := external.push i
      let mut decls : Std.HashMap Name ConstantInfo := {}
      let mut localNames : NameSet := {}
      for ci in data.constants do
        if localNames.contains ci.name then
          throw <| IO.userError s!"Duplicate local constant: {ci.name}"
        localNames := localNames.insert ci.name
        if let .axiomInfo ax := ci then
          unless compilerAxiom data ax do
            throw <| IO.userError s!"Project axiom: {ci.name}"
        if ci.isUnsafe || ci.isPartial then
          unsafeNames := unsafeNames.push ci.name
          continue
        if (Name.isPrefixOf `Paper mod && mod != `Paper.VacuityAudit) ||
            Name.isPrefixOf `Unconditional mod || mod == `BandNoiseAudit then
          active := active.push ci.name
        if let some prev := seen[ci.name]? then
          unless sameEquation prev ci do
            throw <| IO.userError s!"Conflicting project constant: {ci.name}"
          shared := shared + 1
          continue
        seen := seen.insert ci.name ci
        if let .thmInfo _ := ci then thms := thms + 1
        decls := decls.insert ci.name ci
        names := names.push ci.name
      batches := batches.push decls
  unless args.length == mods && args.eraseDups.length == mods do
    throw <| IO.userError "Module count mismatch"
  IO.println s!"{mods} modules, {names.size} constants, {thms} theorem constants"
  IO.println s!"Compiler helpers excluded from replay: {unsafeNames.size}"
  IO.println s!"Identical shared equational theorem records: {shared}"
  let used ← checkedClosure env names active
  for n in unsafeNames do
    if used.contains n then throw <| IO.userError s!"Used unsafe declaration {n}"
  if args.contains "Paper" then
    checkOriginal env
    checkManuscript env
    checkPrecision env
    checkApplications env
    checkQuantifiers env
    checkArxivS3 env
    checkArxivFull env
    checkRelease env
  if args.contains "Unconditional" then
    checkRepaired env
  if args.contains "Paper" then
    checkSeeded env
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
