# Raw lattice output (copied 2026-11-16)

Run parameters (beta, L, seed, thermalisation, measurements, threads) are in the `#` header line of each `.txt`;
the `.err` files are the run logs (thermalisation and measurement timing).

| Files | Program | Source machine |
|---|---|---|
| `b570`, `b585`, `b600`, `b620`, `b620_24`, `t60` | `01_code/lattice/su3_glueball.c` (glueball) | the author's workstation |
| `m570_32`, `m600_32`, `mcrg_queue.sh` | `01_code/lattice/su3_mcrg.c` (MCRG) | the author's workstation |
| `m585_32`, `m570_16`, `m600_16` | `01_code/lattice/su3_mcrg.c` (MCRG) | laptop WSL `/tmp/mcrg` |

`t60` is a short test run and is not used in the paper. `b620` (18^3 x 24) gives the finite-volume value
2.74(23) quoted in the paper; the paper's table uses `b620_24`.

## What is retained

The full measurement stream of every run: per-bin plaquette, glueball and Wilson-loop correlators
(`su3_glueball`), and per-measurement blocked loop averages and Schwinger-Dyson matrices (`su3_mcrg`).
Gauge configurations are not retained; every lattice number in the paper is computed from these streams.
`SHA256SUMS` lists checksums of the files the paper uses.

## Reproduction

From the repository root, on Linux or WSL (bash, gcc with OpenMP, python3 with numpy and matplotlib):

```
bash 01_code/lattice/reproduce.sh          # check: verify checksums, re-analyse, compare with 02_results/*.csv
bash 01_code/lattice/reproduce.sh smoke    # compile both programs, run tiny lattices
bash 01_code/lattice/reproduce.sh full     # rerun every simulation from the recorded seeds (days)
```

Verified 2026-11-16 (check and smoke) with Linux 6.18 (WSL2) x86_64, gcc 11.4.0, Python 3.10.12,
numpy 2.2.6, matplotlib 3.10.9: checksums OK, `glueball_results.csv` and `mcrg_results.csv` reproduced
exactly (all fields within 1e-6 relative).

Expected values: m_G/sqrt(sigma) = 2.49(6), 3.02(19), 3.18(18), 3.53(25) at beta = 5.70, 5.85, 6.00, 6.20;
Dobrushin constants of the fitted blocked actions as in `02_results/mcrg_results.csv`.

A rerun with `full` reproduces the results within the quoted errors, not bit for bit: the Markov chain uses
per-site random streams and is independent of the thread count, but measurement sums are OpenMP reductions
whose order depends on the threads, and `-march=native` can change rounding between CPUs.
