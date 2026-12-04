/-
  Which DT declarations do the manuscript headlines actually use? (cf. YM's
  verification/declaration-usage.tsv). Report only.

  Roots: the 26 headline theorems frozen in `VerifyDT.lean`. For every DT module, counts
  the theorems it defines and how many of them lie in the dependency closure of the
  roots ("used"). Unused theorems are not wrong: they are auxiliary results, stated
  for completeness or used by Sage-facing documentation, but no headline depends on them.

  Run: `lake env lean verification/UsageDT.lean` (after `lake build`).
-/

import DynamicTheory
import Lean

open Lean Elab Command

private def projectModule (m : Name) : Bool :=
  [`Layer1, `Layer2, `Layer3].any (·.isPrefixOf m) ||
    [`Basic, `DynamicTheory, `PhyslibCompat].contains m

private def headlineRoots : List Name := [
  `DTWilliams.IntegratingFactor.universal_integrating_factor,
  `DTWilliams.AbsoluteVelocity.absolute_velocity_unique,
  `DTWilliams.Entropy.entropy_increase_isolated,
  `DTWilliams.Sylvester.T1_5_sylvester_iff,
  `DTWilliams.SignatureNecessity.lorentzian_split,
  `DTWilliams.SignatureInertia.signature_eq_one_n,
  `DTWilliams.Connection.weyl_connection,
  `DTWilliams.Minkowski5.minkowski5_det,
  `DTWilliams.Minkowski5.SR_reduction,
  `DTWilliams.PhyslibBridge.Q5_eq_minkowski,
  `DTWilliams.DiracFactorisation.no_diracData_of_comm,
  `DTWilliams.PositivityRoute.positivity_selects_first_order,
  `DTWilliams.DiracWithFields.magnetic_coupling,
  `DTWilliams.London.london_holonomy,
  `DTWilliams.Colour.commutant,
  `DTWilliams.ColourNormalisation.action_density,
  `DTWilliams.GaugeRestriction.noflux_preserved,
  `DTWilliams.GaugeRestriction.profile_normalised,
  `DTWilliams.Colour.real_commutant_complex_linear,
  `DTWilliams.GaugeRestriction.edge_curvature_ND,
  `DTWilliams.Colour.symmetry_group_N,
  `DTWilliams.Equilibrium.equilibrium_criterion,
  `DTWilliams.Universality.global_universal_factor,
  `DTWilliams.MaxwellRelations.maxwell_relation,
  `DTWilliams.StabilityMetric.signature_flip,
  `DTWilliams.ForceDensity.Kforce_4_classical]

run_cmd do
  let env ← getEnv
  let owner (n : Name) : Option Name :=
    (env.getModuleIdxFor? n).map fun idx => env.header.modules[idx.toNat]!.module
  -- dependency closure of the roots, restricted to DT modules
  let mut seen : NameSet := {}
  let mut pending : Array Name := headlineRoots.toArray
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n, owner n with
    | some ci, some m => if projectModule m then pending := pending ++ ci.getUsedConstantsAsSet.toArray
    | _, _ => pure ()
  -- per-module counts of theorems
  let mut table : Std.HashMap Name (Nat × Nat) := {}
  for (n, ci) in env.constants.toList do
    if n.isInternal then continue
    let .thmInfo _ := ci | continue
    let some m := owner n | continue
    unless projectModule m do continue
    let (t, u) := table.getD m (0, 0)
    table := table.insert m (t + 1, if seen.contains n then u + 1 else u)
  let rows := table.toArray.qsort (fun a b => a.1.toString < b.1.toString)
  let mut tt := 0
  let mut tu := 0
  for (m, (t, u)) in rows do
    tt := tt + t; tu := tu + u
    logInfo m!"USAGE {m}: {u} of {t} theorems used by the headlines"
  logInfo m!"USAGE_TOTAL {tu} of {tt} DT theorems lie in the dependency closure of the {headlineRoots.length} headlines"
