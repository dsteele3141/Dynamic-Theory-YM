/-
  Independent verification of DT's Lean corpus (adapted from YM's VerifyJoint.lean).

  1. KERNEL REPLAY. Collect every DT declaration reachable from EVERY `DTWilliams`
     theorem, then re-check all of them with the Lean kernel in a fresh environment that
     contains only the pinned external libraries (Lean core, Mathlib, Physlib). Fails on
     a project axiom, an unsafe/partial dependency, a non-standard axiom anywhere in the
     footprint, or any mismatch between the replayed and the submitted proof.
  2. STATEMENT COMPARISON. The headline theorems listed in `verification/Reference.lean`
     must have EXACTLY (Expr-equal) the types frozen there. Fails on any difference, so
     a headline statement cannot drift (e.g. be weakened) without the frozen reference
     being changed visibly.
  3. TAUTOLOGY SCAN (report only). Lists every `DTWilliams` theorem whose conclusion is
     one of its own hypotheses or a direct instance of one. Such a theorem is true but proves nothing;
     the list is for human review.

  Run: `lake env lean verification/VerifyDT.lean` (after `lake build`).
-/

import DynamicTheory
import Lean
import Lean.Replay

set_option autoImplicit false

namespace DTVerify

open Lean Elab Command Meta

private def projectModule (m : Name) : Bool :=
  [`Layer1, `Layer2, `Layer3].any (·.isPrefixOf m) ||
    [`Basic, `DynamicTheory, `PhyslibCompat].contains m

private def standardAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

/-- Every non-internal theorem DEFINED IN A DT MODULE, whatever its namespace (DT's
`AxiomCheck.lean` only scans the `DTWilliams` namespace). -/
def dtTheorems (env : Environment) : Array Name :=
  env.constants.fold (init := #[]) fun acc n ci =>
    match ci with
    | .thmInfo _ =>
      let own := match env.getModuleIdxFor? n with
        | some idx => projectModule env.header.modules[idx.toNat]!.module
        | none => false
      if own && !n.isInternal then acc.push n else acc
    | _ => acc

def replayProofs (roots : Array Name) : CommandElabM Unit := do
  let env := (← getEnv).setExporting false
  let mut seen : NameSet := {}
  let mut boundary : NameSet := {}
  let mut project : Std.HashMap Name ConstantInfo := {}
  let mut pending := roots
  for n in roots do
    let axioms ← liftCoreM (collectAxioms n)
    unless axioms.all standardAxioms.contains do
      throwError "Unexpected axiom at {n}: {axioms}"
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.checked.get.find? n | throwError "Missing declaration {n}"
    let some idx := env.getModuleIdxFor? n | throwError "Missing source owner for {n}"
    if !projectModule env.header.modules[idx.toNat]!.module then
      boundary := boundary.insert n
      continue
    if ci.isUnsafe || ci.isPartial then throwError "Unsafe or partial project dependency {n}"
    if ci matches .axiomInfo _ then throwError "Project axiom {n}"
    project := project.insert n ci
    pending := pending ++ ci.getUsedConstantsAsSet.toArray
    if let .inductInfo i := ci then pending := pending ++ i.all.toArray
  let externals := env.header.modules.filterMap fun m =>
    if projectModule m.module then none else some ({module := m.module} : Import)
  let base ← liftIO <| importModules externals {}
  for m in base.header.modules do
    if projectModule m.module then throwError "Project module in replay base: {m.module}"
  for n in boundary do
    unless (base.checked.get.find? n).isSome do throwError "Missing pinned external dependency: {n}"
  for (n, _) in project do
    if (base.checked.get.find? n).isSome then throwError "Project declaration already in base: {n}"
  logInfo m!"REPLAY_START project={project.size} external={boundary.size} roots={roots.size}"
  let checked ← liftIO <| Lean.Kernel.Environment.replay project base.toKernelEnv
  for n in roots do
    let some (.thmInfo verified) := checked.find? n | throwError "Failed to replay {n}"
    let some (.thmInfo submitted) := project[n]? | throwError "Missing submitted proof for {n}"
    unless verified.levelParams == submitted.levelParams && verified.type == submitted.type &&
        verified.value == submitted.value do throwError "Kernel proof differs from submission at {n}"
  logInfo m!"REPLAY_PASS project={project.size} external={boundary.size} roots={roots.size}"

/-- Theorems whose conclusion is one of their hypotheses, or a direct instance of one
(the hypothesis applied to some arguments). Such a theorem holds by `exact h _ _`. -/
def tautologies (names : Array Name) : MetaM (Array Name) := do
  let env ← getEnv
  let mut out := #[]
  for n in names do
    let some ci := env.find? n | continue
    let hit ← withCurrHeartbeats <| withTheReader Core.Context ({ · with maxHeartbeats := 20000000 }) <|
      forallTelescopeReducing ci.type fun xs concl => do
      for x in xs do
        let t ← inferType x
        unless (← isProp t) do continue
        let ok ← try
            withNewMCtxDepth <| withReducible do
              let (_, _, body) ← forallMetaTelescopeReducing t
              isDefEq body concl
          catch _ => pure false
        if ok then return true
      return false
    if hit then out := out.push n
  return out

end DTVerify

/-! ## Frozen headline statements (statement comparison)

Each `DTRef.<name> : Prop` is the statement of one manuscript-headline theorem, frozen
on 11 Nov 2026 from Dynamic-Theory-GR-SM (branch dt-ym-su3-bridge). The check below
requires the theorem's type to be alpha-equivalent to it. To change a headline statement,
the frozen reference must be changed too, visibly, in this file. No `sorry` is used. -/

namespace DTRef
universe u

open DTWilliams.IntegratingFactor in
def universal_integrating_factor : Prop :=
  ∀ (C : CompositeIF), ∃ φ f fh : ℝ → ℝ,
    (∀ q s, Real.exp (C.L q s) = φ q * f s) ∧ (∀ q sh, Real.exp (C.Lh q sh) = φ q * fh sh)

open DTWilliams.AbsoluteVelocity in
def absolute_velocity_unique : Prop :=
  ∀ (φ : ℝ → ℝ), (StrictMono φ ∨ StrictAnti φ) →
    ∀ {a b : ℝ}, IsAbsoluteVelocity φ a → IsAbsoluteVelocity φ b → a = b

def entropy_increase_isolated : Prop :=
  ∀ (heat S_A S_B : ℝ), heat ≤ S_B - S_A → heat = 0 → S_A ≤ S_B

def T1_5_sylvester_iff : Prop :=
  ∀ (a b c : ℝ), (∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → 0 < a * x ^ 2 + 2 * b * x * y + c * y ^ 2) ↔
    (0 < a ∧ 0 < a * c - b ^ 2)

open DTWilliams.SignatureNecessity in
def lorentzian_split : Prop :=
  ∀ {n : ℕ} (h : (Fin n → ℝ) → ℝ), (∀ x, x ≠ 0 → 0 < h x) → h 0 = 0 →
    ∀ {x : Fin n → ℝ}, x ≠ 0 → 0 < Q h 1 0 ∧ Q h 0 x < 0

open DTWilliams.SignatureInertia in
def signature_eq_one_n : Prop :=
  ∀ {n : ℕ} (h : (Fin n → ℝ) → ℝ), h 0 = 0 → (∀ x, x ≠ 0 → 0 < h x) →
    (0 < Q h ((1, 0) : E n)) ∧
    (∀ u v : E n, LinearIndependent ℝ ![u, v] →
        ∃ w ∈ Submodule.span ℝ ({u, v} : Set (E n)), w ≠ 0 ∧ Q h w < 0) ∧
    (∀ x : Fin n → ℝ, x ≠ 0 → Q h ((0, x) : E n) < 0) ∧
    (∀ V : Submodule ℝ (E n), (∀ w ∈ V, w ≠ 0 → Q h w < 0) → Module.finrank ℝ V ≤ n)

open DTWilliams.Connection in
def weyl_connection : Prop :=
  ∀ {ι : Type u} [Fintype ι] (g : ι → ι → ℝ) (dg : ι → ι → ι → ℝ) (ginv : ι → ι → ℝ) (f : ℝ)
    (df φ : ι → ℝ), f ≠ 0 → (∀ s, df s = 2 * f * φ s) → ∀ (k i j : ι),
    (∑ s, (ginv k s / f) * Γ₁ (dgf g dg f df) s i j)
      = Γ₂ dg ginv k i j + ∑ s, ginv k s * (g s i * φ j + g s j * φ i - g i j * φ s)

open DTWilliams.Minkowski5 in
def minkowski5_det : Prop := (Matrix.diagonal ![(1 : ℝ), -1, -1, -1, -1]).det = 1

open DTWilliams.Minkowski5 in
def SR_reduction : Prop :=
  ∀ (γ gu : ℝ → ℝ) (a0 dgamma_dx : ℝ) (s : ℝ), DifferentiableAt ℝ γ s →
    DifferentiableAt ℝ gu s → deriv γ s = 0 →
    deriv (fun s => γ s * gu s) s = dgamma_dx → γ s * deriv gu s = dgamma_dx

open Matrix DTWilliams.DiracFactorisation DTWilliams.PhyslibBridge in
def Q5_eq_minkowski : Prop :=
  ∀ (x0 x1 x2 x3 x4 : ℝ), DTWilliams.Minkowski5.Q5 x0 x1 x2 x3 x4 =
    vec5 x0 x1 x2 x3 x4 ⬝ᵥ (minkowskiMatrix *ᵥ vec5 x0 x1 x2 x3 x4)

open DTWilliams.DiracFactorisation in
def no_diracData_of_comm : Prop :=
  ∀ {R : Type u} [CommRing R], (2 : R) ≠ 0 → IsEmpty (DiracData R)

open DTWilliams.PositivityRoute in
def positivity_selects_first_order : Prop :=
  ∀ {n : ℕ}, (∀ ψ : Fin n → ℂ, 0 ≤ diracDensity ψ) ∧
    (∃ (ω : ℝ) (c : ℂ), c ≠ 0 ∧ kgDensity ω c < 0)

open Matrix DTWilliams.DiracWithFields in
open Complex (I) in
def magnetic_coupling : Prop :=
  ∀ (xd1 xd2 xd3 xd4 s1 s2 s3 n1 n2 n3 E1 E2 E3 B1 B2 B3 V0 V1 V2 V3 : ℂ),
    -(I/2) * (∑ j, ∑ k,
        Ffield E1 E2 E3 B1 B2 B3 V0 V1 V2 V3 j k
          * sigma xd1 xd2 xd3 xd4 s1 s2 s3 n1 n2 n3 j k)
      = 2*(B1*s1 + B2*s2 + B3*s3)
        - I*(E1*xd1 + E2*xd2 + E3*xd3)
        - I*V0*xd4
        - I*(V1*n1 + V2*n2 + V3*n3)

def london_holonomy : Prop :=
  ∀ (n : ℤ), Complex.exp ((n : ℂ) * (2 * Real.pi * Complex.I)) = 1

open Matrix DTWilliams.Colour in
def commutant : Prop :=
  ∀ (U : B), (∀ j, Commute (Γ j) U) ↔ ∃ V : M3, U = Matrix.scalar (Fin 4) V

open Matrix Complex DTWilliams.GaugeRestriction DTWilliams.ColourNormalisation in
def action_density : Prop :=
  ∀ (g : ℝ), g ≠ 0 → ∀ (F G : Fin 8 → ℝ),
    (1 / (2 * (g : ℂ) ^ 2)) *
        (((-I * g) • ∑ a, (F a : ℂ) • T a) * ((-I * g) • ∑ b, (G b : ℂ) • T b)).trace =
      -(1 / 4 : ℂ) * ∑ a, (F a * G a : ℝ)

open Matrix DTWilliams.GaugeRestriction in
def noflux_preserved : Prop :=
  ∀ (K : Matrix (Fin 4) (Fin 4) ℂ) (g : Coord 4 → M3),
    (∀ x, g x ∈ Matrix.unitaryGroup (Fin 3) ℂ) → ∀ (Ψ : Coord 5 → Fin 4 → Fin 3 → ℂ),
    (∀ z : Coord 5, z (Fin.last 4) = 0 → current K (Ψ z) = 0) →
    ∀ (z : Coord 5), z (Fin.last 4) = 0 → current K (colourAct (g (proj z)) (Ψ z)) = 0

def profile_normalised : Prop :=
  ∀ (M : ℝ), 0 < M → ∫ y in Set.Ioi (0 : ℝ), DTWilliams.GaugeRestriction.profile M y ^ 2 = 1

open DTWilliams.Colour in
def real_commutant_complex_linear : Prop :=
  ∀ (U : V →ₗ[ℝ] V), (∀ j v, U (act (Complex.I • Γ j) v) = act (Complex.I • Γ j) (U v)) →
    ∀ (c : ℂ) (v : V), U (c • v) = c • U v

open DTWilliams.GaugeRestriction in
open scoped Matrix.Norms.Frobenius in
def edge_curvature_ND : Prop :=
  ∀ (B : Connection 5), Differentiable ℝ (B (Fin.last 4)) →
    (∀ w : Coord 5, w (Fin.last 4) = 0 → B (Fin.last 4) w = 0) →
    ∀ (z : Coord 5), z (Fin.last 4) = 0 → ∀ (μ : Fin 4),
    partialD (B μ.castSucc) (Fin.last 4) z = 0 → curvature B μ.castSucc (Fin.last 4) z = 0

open DTWilliams.Colour in
def symmetry_group_N : Prop :=
  ∀ (n : ℕ) (U : Bn n), (U ∈ unitary (Bn n) ∧ ∀ j, Commute (Γn n j) U) ↔
    ∃ V ∈ unitary (Mn n), U = Matrix.scalar (Fin 4) V

def equilibrium_criterion : Prop :=
  ∀ (φ δS δU F δq : ℝ), -δU + F * δq ≤ -(φ * δS) → 0 ≤ δU - F * δq - φ * δS

open DTWilliams.Universality in
def global_universal_factor : Prop :=
  ∀ {ι : Type u} {L : ι → ℝ → ℝ → ℝ}, PairwiseConsistent L → ∀ (i₀ : ι) (s₀ : ℝ),
    ∃ (φ : ℝ → ℝ) (f : ι → ℝ → ℝ), ∀ i q s, Real.exp (L i q s) = φ q * f i s

open DTWilliams.MaxwellRelations in
def maxwell_relation : Prop :=
  ∀ (P : ℝ → ℝ → ℝ), ContDiff ℝ 2 (uncurry2 P) → ∀ (x y : ℝ),
    deriv (fun y => px P x y) y = deriv (fun x => py P x y) x

open DTWilliams.StabilityMetric in
def signature_flip : Prop :=
  ∀ (f h1 h2 h3 : ℝ), 0 < f → 0 < h1 → 0 < h2 → 0 < h3 →
    (0 < stabForm f h1 h2 h3 1 0 0 0 ∧ 0 < stabForm f h1 h2 h3 0 1 0 0 ∧
     0 < stabForm f h1 h2 h3 0 0 1 0 ∧ 0 < stabForm f h1 h2 h3 0 0 0 1) ∧
    (0 < gHatForm h1 h2 h3 1 0 0 0 ∧ gHatForm h1 h2 h3 0 1 0 0 < 0 ∧
     gHatForm h1 h2 h3 0 0 1 0 < 0 ∧ gHatForm h1 h2 h3 0 0 0 1 < 0)

open Matrix DTWilliams.ForceDensity in
open Complex (I) in
def Kforce_4_classical : Prop :=
  ∀ (E1 E2 E3 B1 B2 B3 ρ J1 J2 J3 c : ℂ),
    (1 / c) * (Ften E1 E2 E3 B1 B2 B3 0 0 0 0).mulVec ![I*c*ρ, J1, J2, J3, 0] 4 = 0

end DTRef

namespace DTVerify
open Lean Elab Command Meta

/-- (theorem, frozen reference) pairs. -/
def headlines : List (Name × Name) := [
  (`DTWilliams.IntegratingFactor.universal_integrating_factor, `DTRef.universal_integrating_factor),
  (`DTWilliams.AbsoluteVelocity.absolute_velocity_unique, `DTRef.absolute_velocity_unique),
  (`DTWilliams.Entropy.entropy_increase_isolated, `DTRef.entropy_increase_isolated),
  (`DTWilliams.Sylvester.T1_5_sylvester_iff, `DTRef.T1_5_sylvester_iff),
  (`DTWilliams.SignatureNecessity.lorentzian_split, `DTRef.lorentzian_split),
  (`DTWilliams.SignatureInertia.signature_eq_one_n, `DTRef.signature_eq_one_n),
  (`DTWilliams.Connection.weyl_connection, `DTRef.weyl_connection),
  (`DTWilliams.Minkowski5.minkowski5_det, `DTRef.minkowski5_det),
  (`DTWilliams.Minkowski5.SR_reduction, `DTRef.SR_reduction),
  (`DTWilliams.PhyslibBridge.Q5_eq_minkowski, `DTRef.Q5_eq_minkowski),
  (`DTWilliams.DiracFactorisation.no_diracData_of_comm, `DTRef.no_diracData_of_comm),
  (`DTWilliams.PositivityRoute.positivity_selects_first_order, `DTRef.positivity_selects_first_order),
  (`DTWilliams.DiracWithFields.magnetic_coupling, `DTRef.magnetic_coupling),
  (`DTWilliams.London.london_holonomy, `DTRef.london_holonomy),
  (`DTWilliams.Colour.commutant, `DTRef.commutant),
  (`DTWilliams.ColourNormalisation.action_density, `DTRef.action_density),
  (`DTWilliams.GaugeRestriction.noflux_preserved, `DTRef.noflux_preserved),
  (`DTWilliams.GaugeRestriction.profile_normalised, `DTRef.profile_normalised),
  (`DTWilliams.Colour.real_commutant_complex_linear, `DTRef.real_commutant_complex_linear),
  (`DTWilliams.GaugeRestriction.edge_curvature_ND, `DTRef.edge_curvature_ND),
  (`DTWilliams.Colour.symmetry_group_N, `DTRef.symmetry_group_N),
  (`DTWilliams.Equilibrium.equilibrium_criterion, `DTRef.equilibrium_criterion),
  (`DTWilliams.Universality.global_universal_factor, `DTRef.global_universal_factor),
  (`DTWilliams.MaxwellRelations.maxwell_relation, `DTRef.maxwell_relation),
  (`DTWilliams.StabilityMetric.signature_flip, `DTRef.signature_flip),
  (`DTWilliams.ForceDensity.Kforce_4_classical, `DTRef.Kforce_4_classical)]

def compareStatements : CommandElabM Unit := do
  let env ← getEnv
  let mut bad : Nat := 0
  for (thm, ref) in headlines do
    let some (.thmInfo t) := env.find? thm | throwError "Missing headline theorem {thm}"
    let some (.defnInfo r) := env.find? ref | throwError "Missing frozen reference {ref}"
    unless t.levelParams.length == r.levelParams.length do
      throwError "Universe parameters differ for {thm}: {t.levelParams} vs {r.levelParams}"
    let rv := r.value.instantiateLevelParams r.levelParams (t.levelParams.map Level.param)
    -- exact (alpha-equivalent) match, or equal after unfolding INSTANCES only (the
    -- reference is elaborated under different `open`s, which can pick a different but
    -- equivalent instance path for numerals, casts and `≠`); no other unfolding.
    let same ← if t.type == rv then pure true else
      liftTermElabM <| withTransparency .instances <| Meta.isDefEq t.type rv
    if same then
      logInfo m!"TYPE_MATCH {thm}{if t.type == rv then "" else " (up to instances)"}"
    else
      bad := bad + 1
      logError m!"TYPE_MISMATCH {thm}\n  theorem:   {t.type}\n  reference: {rv}"
  if bad > 0 then throwError "STATEMENT_COMPARISON_FAILED {bad} of {headlines.length}"
  logInfo m!"STATEMENT_COMPARISON_PASS {headlines.length} headline theorems match their frozen statements"

end DTVerify

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let roots := DTVerify.dtTheorems env
  if roots.isEmpty then throwError "no DTWilliams theorems found"
  let outside := roots.filter fun n => !(`DTWilliams).isPrefixOf n
  logInfo m!"OUTSIDE_DTWILLIAMS {outside.size} DT theorems are not under `DTWilliams` (not seen by AxiomCheck.lean): {outside.toList}"
  DTVerify.compareStatements
  DTVerify.replayProofs roots
  let taut ← liftTermElabM (DTVerify.tautologies roots)
  logInfo m!"TAUTOLOGY_SCAN {taut.size} of {roots.size} theorems have a conclusion equal to a hypothesis: {taut.toList}"
