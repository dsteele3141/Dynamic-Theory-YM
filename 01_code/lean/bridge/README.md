# YangMillsBridge: DT's pure SU(3) colour sector and the YM construction

A separate Lean sub-project, not part of the `DynamicTheory` library build. It
specialises the Lean-verified Yang–Mills construction
[yang-mills-group/OpenAI-YM-20261028](https://github.com/yang-mills-group/OpenAI-YM-20261028)
(Apache-2.0, pinned to commit `3456e5e`) to the gauge group SU(3), and links that
SU(3) to DT's own definitions.

## Why a separate project

YM is pinned to Lean `v4.32.0` and Mathlib `81a5d257`. DT is on Lean `v4.34.1`.
Lean cannot load `.olean` files built by another toolchain, so the bridge has its own
`lean-toolchain`, `lakefile.toml` and `lake-manifest.json`.

DT modules the bridge needs are **shared, not re-implemented**: `Layer2/Lean/` and
`Layer3/Lean/` here hold byte-identical copies of DT's files at the same relative
paths (so their `import` lines are identical too). They import Mathlib only, and build
under both toolchains: here as the `DTShared` library (4.32.0), in DT as ordinary
targets checked by DT's `AxiomCheck.lean` (4.34.1). `scripts/check_shared.sh` fails
if any copy differs from DT's file.

| Shared DT file | Content |
| --- | --- |
| `Layer2/Lean/T2_1_Minkowski5D.lean` | DT's 5D form `Q5` (T2.1, Williams eq 60) |
| `Layer3/Lean/T_Q14_ColourCommutant.lean` | Williams' 5D Clifford algebra; the symmetries of DT's 3-block colour field are `1₄ ⊗ U(3)` |
| `Layer3/Lean/T_Q15_ColourNormalisation.lean` | Gell-Mann generators, `tr(T_a T_b) = δ_ab/2`; Hermitian ↔ anti-Hermitian convention; `−¼ F^a F^a = (1/(2g²)) tr 𝔉𝔉` |
| `Layer3/Lean/T_Q16_GaugeRestriction.lean` | Mass-axis-independent colour connection: `𝒜_y = 0`, `∂_y 𝒜 = 0`, `𝔉_{μy} = 0`, 4D curvature, gauge covariance, `D_y = ∂_y`, no-flux current colour invariant |

## Bridge modules (need YM)

- `YangMillsBridge/SU3.lean`: SU(3) as a `YM.Gauge` (3×3 unitary, det = 1); the
  eight generators lie in its Lie algebra; every Lie algebra element is traceless and
  a real combination of them; `theorem DTYM.SU3.simple : SUthree.Simple`.
- `YangMillsBridge/ConcreteSU3.lean`: `su3 : YangMills.GaugeGroup`, `su3Simple`, and
  YM's headline statements for SU(3):
  - `su3Theory`: the public `jointExistence` statement
  - `su3Existence`: `YM.Nonperturbative.existence` (full Wightman/OPE/trace specification)
  - `su3Constructed`: `YangMills.constructed`, the construction witness
- `YangMillsBridge/ColourLink.lean`: `dt_colour_symmetry_eq_SUthree`: the unitary
  symmetries of DT's colour field with unit colour determinant are exactly `SUthree`.
- `YangMillsBridge/Spacetime.lean`: DT coordinates are time first, YM's are time last.
  `toYM` (the permutation `finRotate 4`, a linear equivalence) sends DT
  `(x⁰, x¹, x², x³)` to YM `Spacetime`; `minkowskiSquare_toYM`: YM's Minkowski square
  is DT's own `Q5` at the edge `y = 0`; forward cone and spacelike sets match;
  `toYM` is also a Euclidean isometry (the lattice metric); `naive_map_wrong`: the
  unpermuted identification gets the metric wrong.
- `YangMillsBridge/Lorentz.lean`: `lorentz_transport`: a linear map of DT coordinates has
  determinant 1 and preserves DT's form (`Q5` at `y = 0`) and forward cone iff its
  conjugate by `toYM` satisfies the three conditions defining YM's `ProperLorentz`. So
  YM's Poincaré covariance (W2) is covariance under DT's proper orthochronous Lorentz group.
- `YangMillsBridge/WilsonPrescription.lean` (milestone 5): YM's lattice weight is
  `exp(−β Σ (1 − Re tr U_p/N))` (ℏ = 1 absorbed in β). `plaquette_term`: for every
  anti-Hermitian `X`, `1 − Re tr(exp X)/N = −tr(X²)/(2N) + R` with `|R| ≤ (tr X²)²/(24N)`
  (spectral theorem; no smallness assumption). `wilson_beta_matching`: with
  `U_p = exp(a² 𝔉)`, the Wilson weight equals DT's adopted action density
  `a⁴ (−(1/g²) tr 𝔉²)` up to an explicit O(a⁸) exactly when `β = 2N/g²`
  (`beta_unique`), i.e. `β = 6/g²` for SU(3); `su3_density` turns this into
  `½ Σ_a (F^a)²` per μ<ν with T_Q15's `tr(T_a T_b) = δ_ab/2`.
  `bare_coupling_asymptotically_free`: for any family with YM's `WilsonRegularity`,
  `g²(a) = 2N/β(a)` obeys `g² log(1/a) → 2N/slope` and `g² → 0`.
  `dt_su3_wilson_prescription`: YM's SU(3) existence theorem with that statement
  attached to the same family. Numerical cross-check: `scripts/wilson_expansion_check.sage`.
- `YangMillsBridge/Observables.lean` (milestone 6): DT's action-density observable on
  the lattice, `e_x = Σ_{μ<ν} (1 − Re tr U_p/N)`, with `wilsonEnergy = Σ_x e_x`.
  `actionDensity_admissible`: `e_x` is continuous, invariant under YM's gauge action
  `U(x,i) ↦ t(x) U(x,i) t(x+e_i)⁻¹`, and local, i.e. it satisfies the conditions YM's
  `WilsonRegularity` imposes on every lattice insertion.
- `YangMillsBridge/Existence.lean` (milestone 6): **`dt_pure_colour_sector`**, the
  DT-facing endpoint, built on `YangMills.constructed` (the stronger target the YM
  working group verified, keeping the construction certificate `C.Makes`). From ONE
  witness `C`: DT's colour symmetry is the gauge group used; DT's metric at `y = 0` is
  YM's Minkowski square; `g² = 6/β` is asymptotically free; and for every volume
  sequence one hierarchy `T` with YM's four public properties, the contact extension,
  the Wightman axioms, and the trace coefficient `24/π⁴` (`su3_finrank`:
  dim_ℝ su(3) = 8). Negative check `centralU1_excluded`: the central U(1) of U(3)
  commutes with DT's Clifford structure but is not in the colour group.
- `YangMillsBridge/OneLoop.lean`: YM proves its running bound with slope `2 b0 G`,
  `b0 G = 11 casimir/(48π²)`. `su3_casimir`: for DT's colour group the adjoint Casimir
  is 18 (= 2N² in YM's normalisation −tr XY = N⟨x,y⟩), via YM's `trace_adjoint` at
  `x = diag(i, −i, 0)`. Hence `su3_slope`: `2 b0 = 33/(4π²)`, and `dt_su3_one_loop`:
  for the constructed family, `g²(a) ln(1/a) → 8π²/11` (`α_s ln(1/a) → 2π/11`,
  β₀ = 11): standard one-loop asymptotic freedom of pure SU(3).
  `beta_normalisation_unique`: requiring that running for `g² = c/β` forces `c = 6`, so
  `β = 6/g²` is fixed without the classical continuum step (P1); P1 itself is checked
  numerically by `scripts/plaquette_continuum_check.py`.
- `YangMillsBridge/TraceField.lean`: YM's trace test compares the stress-tensor trace Θ
  with a free field `square4 = ¼ Σ F^aF^a` (DT's Lagrangian density). `square4_su3`
  (by `rfl`) and `dt_free_density_correlator`: for SU(3) its free two-point function is
  24/(π⁴|x−y|⁸) (YM's `wick_norm`, dim su(3) = 8).
- `YangMillsBridge/FreePhoton.lean`: DT's Maxwell sector (E2). U(1) as a YM `Gauge`
  (`Uone`, Lie algebra iℝ, `Uone_lieDim = 1`); `dt_free_photon_hierarchy`: YM's free
  Maxwell model for U(1) satisfies YM's full Euclidean `Hierarchy` (reflection positive);
  `dt_free_photon_correlator`: ⟨(¼F²)(¼F²)⟩ = 3/(π⁴|x−y|⁸). Euclidean level only: the
  Wightman reconstruction is not formalised (YM's is internal to its interacting theory).
- `YangMillsBridge/AxiomAudit.lean`: scans every `DTYM` and `DTWilliams` declaration
  (231) with `collectAxioms` and FAILS the build on `sorryAx` or any
  axiom beyond `propext`, `Classical.choice`, `Quot.sound` (tested: a planted `sorry`
  fails it).

Nothing imports YM's `Challenge.lean`. `#print axioms` for every bridge endpoint:
`[propext, Classical.choice, Quot.sound]`.

## What it does and does not establish

For SU(3) it gives exactly what YM gives: a four-dimensional Wightman QFT obtained as
a continuum limit of Wilson lattice gauge theory (along subsequences). As the YM review
group noted for YM itself, it does **not** prove that the limit is unique and does
**not** prove a mass gap. Pure SU(3) Yang–Mills only: no quarks, no electroweak sector,
flat spacetime only (a sector choice, not a consequence of `u⁴ = 0`).

The DT side is matched classically: colour group (Q14; N = 3 is an input, SELECTED by
data), mass-axis-independent 4D gauge field (Q16), coordinates and metric, generator
normalisation and action density (Q15). The Wilson prescription is tied to DT's
adopted action by the exact plaquette expansion and `β = 6/g²` (milestone 5).

Still open, stated as precise propositions:
- (P1) For a smooth connection, the lattice plaquette is `exp(a² 𝔉_{μν}(x) + O(a³))`
  and `Σ_x a⁴ → ∫` (the classical continuum step; used, not proved).
- (P2) The DT action-density insertion `e_x` is among the tokens of the constructed
  family, and YM's reconstructed `Hierarchy.centeredTrace` is its renormalised
  continuum limit (DT's `tr 𝔉²`). YM's public interface does not expose its tokens
  (`C.book.Token`) or the definition of `centeredTrace`, so this cannot be proved
  from it; `actionDensity_admissible` shows only that `e_x` is of the admissible kind.
  Until (P2), `24/π⁴` is a statement about YM's trace field, not yet about DT's. No claim is made that the
constructed family's `slope` equals the one-loop value, nor any `α_s(μ)` scheme
matching. The prescription is an ADOPTED quantisation: DT does not specify its own
regulator, and the YM family is taken as an admissible realisation.

## Build

```
lake build                    # Lean v4.32.0 via elan; builds DTShared + YangMillsBridge
scripts/check_shared.sh       # shared DT files byte-identical to DT's own
```
A cold build fetches and builds YM and Mathlib (YM alone took ~1h40m and 13.5 GB RAM
on 24 cores). Verified 11 Nov 2026 on the author's workstation against a local, independently
kernel-replayed YM build: `Build completed successfully`, exit 0.

## Licence

The bridge's own files (`YangMillsBridge/`, `YangMillsBridge.lean`, the Lake files)
are Apache-2.0 (see `LICENSE`, `NOTICE`), separate from DT's MIT licence, because they
follow the structure of YM's Apache-2.0 SU(2) files. The shared copies under
`Layer2/` and `Layer3/` are DT's own files, unchanged, under DT's MIT licence.
