# Dynamic Theory: the Standard Model sector beyond tree level

Code and data for the paper *The Standard Model sector of Dynamic Theory beyond tree
level* (D. Steele, 2026). It continues *Recovery of the gravitational and particle sectors
in Dynamic Theory* (Preprints.org, doi:10.20944/preprints202611.0932.v2), whose code is
at <https://github.com/dsteele3141/Dynamic-Theory-GR-SM>.

The Supplementary Materials of the paper give, for every result, the file and the check
that confirms it (code index, section S10, tags L, S, M, T, G, N, Q, E).

**Web pages** (`webpages/`, served at
<https://dsteele3141.github.io/Dynamic-Theory-YM/webpages/>): the Supplementary Materials
as a web page with an anchor on every section, paragraph heading and code tag, each tag
linked to its file here; and an Explainer of the paper's section 8 (the mass gap), which
ties each step to a paragraph of the paper above and to the Lean theorem below, at three
reading levels.

| Folder | Contents |
|---|---|
| `01_code/lean/bridge/` | Lake project `dtym_bridge` (Lean 4.32.0): DT's colour sector meets the hypotheses of the Lean-verified Yang--Mills construction [yang-mills-group/OpenAI-YM-20261028](https://github.com/yang-mills-group/OpenAI-YM-20261028) @ `3456e5e`, pinned as a Lake dependency. `Layer2/Lean`, `Layer3/Lean` hold the DT files shared byte for byte with Dynamic-Theory-GR-SM; `scripts/` the bridge's Sage checks. Apache-2.0 (see its `LICENSE`, `NOTICE`). |
| `01_code/lean/verification/` | `VerifyDT.lean` (kernel replay, frozen headline statements, tautology scan) and `UsageDT.lean`, run in a Dynamic-Theory-GR-SM checkout. |
| `01_code/sage/` | mass-axis, truncation, partner-running, Yukawa/Higgs and renormalisability scripts (SageMath 10.9 / Python 3); `data/` holds the ATLAS alpha_s(Q) tables. |
| `01_code/lattice/` | SU(3) lattice Monte Carlo (C, OpenMP), analysis and the hopping-shift check; `reproduce.sh` regenerates every lattice table and figure. |
| `01_code/figures/` | the mass-axis figure. |
| `02_results/` | output of every script; `lattice_raw/` the full measurement stream of every run, with checksums. |
| `lean/lgt-su3/` | snapshot of an SU(n) port and general-action extension of [mrdouglasny/lgt](https://github.com/mrdouglasny/lgt) (Apache-2.0); see `FORK.md`. |
| `lean/ym-gap/` | conditional continuum mass gap against the same pinned construction. |
| `webpages/` | the Supplementary Materials and the Explainer as web pages (generated; text CC BY 4.0). |

## Reproduce

    cd 01_code/lean/bridge && lake build          # cold build fetches the construction and Mathlib (long)
    sage 01_code/sage/<script>.sage               # or python3 for the .py scripts; compare with 02_results/
    bash 01_code/lattice/reproduce.sh             # lattice: verify inputs, re-analyse, compare (minutes)

Each Sage/Python script stops at the first failed assertion. Lean results use only the
standard axioms (`propext`, `Classical.choice`, `Quot.sound`); no `sorry`.

## Licence

MIT (see `LICENSE`) for the author's own code and data, except `01_code/lean/bridge/` and
`lean/lgt-su3/`, which are Apache-2.0 as stated in their own `LICENSE`/`NOTICE` files,
and the text of `webpages/`, which is CC BY 4.0.

## AI use

Claude Code (Anthropic) was used to draft the SageMath and Lean implementations; the author
reviewed and validated all code and results. The Lean proofs are checked by Lean's kernel.
