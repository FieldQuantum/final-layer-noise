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
