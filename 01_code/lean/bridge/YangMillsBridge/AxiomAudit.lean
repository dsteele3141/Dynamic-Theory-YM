/-
  DT-YM bridge, milestone 6: programmatic axiom audit

  Scans EVERY theorem and definition in this environment whose name starts with
  `DTYM` (bridge) or `DTWilliams` (the shared DT files), collects the axioms each
  depends on (`Lean.collectAxioms`, i.e. the transitive closure through YM, Mathlib
  and Lean core), and THROWS (so `lake build` fails) if any declaration uses
  `sorryAx` or any axiom other than `propext`, `Classical.choice`, `Quot.sound`.
  Unlike DT's `AxiomCheck.lean` (which prints REVIEW), a failure here is a build error.

  YM's `Challenge.lean` (with its `sorry` reference theorem) is not imported anywhere
  in the bridge; the audit would catch it if it were.
-/

import YangMillsBridge.OneLoop
import YangMillsBridge.Quarks
import YangMillsBridge.Electroweak
import YangMillsBridge.Renormalisable
import YangMillsBridge.Lorentz
import YangMillsBridge.FreePhoton
import YangMillsBridge.TraceField

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let prefixes : List Name := [`DTYM, `DTWilliams]
  let standard : List Name := [`propext, `Classical.choice, `Quot.sound]
  let names := env.constants.fold (init := (#[] : Array Name)) fun acc n ci =>
    let keep := match ci with
      | .thmInfo _ => true
      | .defnInfo _ => true
      | _ => false
    if keep && !n.isInternal && prefixes.any (·.isPrefixOf n) then acc.push n else acc
  let mut allAx : Array Name := #[]
  let mut bad : Array (Name × Name) := #[]
  for n in names do
    let ax ← liftCoreM (Lean.collectAxioms n)
    for a in ax do
      if !allAx.contains a then allAx := allAx.push a
      if !standard.contains a then bad := bad.push (n, a)
  let nDTYM := (names.filter (`DTYM).isPrefixOf).size
  let nDTW := (names.filter (`DTWilliams).isPrefixOf).size
  logInfo m!"DT-YM AXIOM AUDIT: {names.size} declarations ({nDTYM} DTYM, {nDTW} DTWilliams); axioms used (union): {allAx.toList}"
  unless bad.isEmpty do
    throwError m!"DT-YM AXIOM AUDIT FAILED: {bad.size} non-standard dependencies, first: {bad.toList.take 10}"
  logInfo m!"DT-YM AXIOM AUDIT: PASS (only propext, Classical.choice, Quot.sound; no sorryAx)"

/-! Endpoint-level confirmation (supplements the programmatic scan). -/
#print axioms DTYM.Existence.dt_pure_colour_sector
#print axioms DTYM.Existence.su3_finrank
#print axioms DTYM.Existence.centralU1_excluded
#print axioms DTYM.Observables.actionDensity_admissible
#print axioms DTYM.Wilson.dt_su3_wilson_prescription
#print axioms DTYM.OneLoop.su3_casimir
#print axioms DTYM.OneLoop.dt_su3_one_loop
#print axioms DTYM.TraceField.dt_free_density_correlator
#print axioms DTYM.TraceField.su3_d2
#print axioms DTYM.TraceField.su3_four_d2
#print axioms DTYM.OneLoop.beta_normalisation_unique
#print axioms DTYM.Lorentz.lorentz_transport
#print axioms DTYM.FreePhoton.dt_free_photon_hierarchy
#print axioms DTYM.FreePhoton.dt_free_photon_correlator
#print axioms DTYM.FreePhoton.Uone_lieDim
#print axioms DTYM.Electroweak.su2_casimir
#print axioms DTYM.Electroweak.dt_weak_beta0
#print axioms DTYM.Electroweak.anomaly_free_iff
#print axioms DTYM.Renormalisable.sm_unique
#print axioms DTYM.Renormalisable.two_fermions
