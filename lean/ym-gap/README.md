# ym-gap: a conditional mass gap for the OpenAI-YM construction

`ConditionalGap.lean` proves, against OpenAI-YM (yang-mills-group/OpenAI-YM-20261028 @ 3456e5e,
Lean 4.32.0), that a lattice clustering hypothesis gives a mass
gap for the constructed Wightman theory `hierarchy F Q`. No `sorry`; standard axioms only
(`propext`, `Classical.choice`, `Quot.sound`).

Check (from the OpenAI-YM tree, which must be built):

    cd <your OpenAI-YM-20261028 checkout, built>
    lake env lean <this repo>/lean/ym-gap/ConditionalGap.lean   # expect no output

Capstone: `constructed_conditional_gap` — for every simple gauge group and volume order, the
constructed theory satisfies all OpenAI-YM `Properties`, and
`0 < m → ClusterHypothesis m → MassGap (hierarchy F Q).theory m`.

The one remaining hypothesis is the open physics:
* `ClusterHypothesis` (H): smeared lattice clustering at rate `m`, uniform as the mesh → 0.

`SinglePhase` (a.e. phase has the selected phase's correlations) is now a theorem: every
phase has a unique vacuum, so `⟨w, E_t w⟩ᵢ → |⟨w⟩ᵢ|²`; averaged clustering makes the
phase average of that limit `|⟨w⟩|²`, so the variance of `⟨w⟩ᵢ` over phases is zero, and
continuity in the phase plus full support of the phase measure give equality everywhere.

## Chain

| Step | Declaration | Status |
|---|---|---|
| Lattice hypothesis (smeared, L¹ form, uniform in mesh/volume) | `ClusterHypothesis` | hypothesis |
| Continuum limit of the bound (any Wilson limit `G`) | `continuum_cluster` | proved |
| Mollifiers, product tests, Fubini split | `Mollify.*` (`point_bound`, `prodTest`, `bumpTest`, `integral_split`) | proved |
| Pointwise clustering of `correlation none` | `converges_read`, `AverageCluster`, `average_of_cluster` | proved |
| Words as public correlations | `pub`, `expect_eq_pub`, `average_pub`, `wordCluster_of_selected` | proved |
| Single phase from averaged clustering (unique vacua, DCT, zero variance) | `continuous_expect`, `phase_mixing`, `future_const`, `singlePhase_of_average` | proved |
| Average → selected phase | `selected_eq_none`, `join_distinct`, `selected_of_average` | proved |
| Word pairs → chamber vectors (unique vacuum) | `pairDecay_of_wordCluster`, `leaps_unique` | proved |
| Span + density + log-convexity | `uniform_of_pairDecay`, `uniform_of_dense`, `semigroup_gap` | proved |
| Chamber gap → Wightman energy gap | `GapTransfer.no_band`, `wightman_no_band`, `energyGap_of_chamber_gap` | proved |
| Headline (energy form) | `conditional_energy_gap F Q` | proved from H + Wilson limit |
| Energy gap → Clay mass gap (Lorentz covariance + boosts) | `diagonal_sym`, `reach`, `massGap_of_energyGap` | proved |
| Headline (Clay form) | `conditional_mass_gap F Q` | proved from H + Wilson limit |
| Capstone (Wilson limit from `constructed`) | `constructed_conditional_gap` | proved from H |

`Mollify.lean` is the scratch copy of the mollifier block (now inlined in `ConditionalGap.lean`).

Notes and plan: DT-YM repo `00_notes/DT-YM-conditional-mass-gap-scoping.md`.
