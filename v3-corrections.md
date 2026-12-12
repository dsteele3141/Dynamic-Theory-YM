# Corrections for DT-YM v3 (Preprints.org 202612.0774)

Collected after v2 (posted 11 Dec 2026). Apply to `07_Preprints org/source` and the Supplementary Materials at the next upload.

| # | Where | Now (v2) | Change to | Evidence |
|---|---|---|---|---|
| 1 | SM Table S1, row "`lgt` fork"; SM §S6 "Window" paragraph | `AxiomCheckSU.lean` (13 November), 17 theorems | 31 theorems, standard axioms only (rerun 12 Dec 2026, lgt-su3 296561f); the file grew after 13 Nov (SU(3)-averaged clustering, Higgs hopping, heavy quarks) | `02_results/lgt_axiom_check.out.txt` |
| 2 | SM Table S1, bridge row | 397 declarations (no saved log at the paper's sources) | wording fine; optionally cite the log and its date | `02_results/bridge_axiom_audit_and_ci.out.txt` (12 Dec line) |
| 3 | SM code index Q2 | no saved output for `hopping_shift.py` | cite `02_results/hopping_shift.out.txt` | that file |
| 4 | Manuscript §3 | "no light colour-octet scalar" | "no massless colour-octet scalar" (what the Lean shows) | Explainer §3 maths reader test, `43_Explainer/06_codex/14_YM-mathematician/results.md` |
| 5 | Manuscript §8 / SM S6, mass gap gloss | "0 < p² < m²" | also say the spectrum has no massless states (Lean `MassGap` excludes them) | `43_Explainer/06_codex/11_YM-paper-roundtrip` |

Web pages already carry notes for 1-3 (build_webpages.py, "Rerun 12 December 2026").
