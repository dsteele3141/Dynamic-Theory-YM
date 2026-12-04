#!/usr/bin/env bash
# Reproduce the lattice results of the DT-YM paper (glueball scaling, MCRG blocking, hopping shift).
#
# Usage, from the repository root (Linux or WSL, bash, gcc with OpenMP, python3 + numpy + matplotlib):
#   bash 01_code/lattice/reproduce.sh            # = check: verify inputs, re-analyse, compare (minutes)
#   bash 01_code/lattice/reproduce.sh smoke      # compile both programs and run tiny lattices (about a minute)
#   bash 01_code/lattice/reproduce.sh full       # rerun every Monte Carlo run of the paper (days on 6-20 cores)
#
# What is retained (see 02_results/lattice_raw/README.md): the full measurement streams of every run
# (per-bin plaquette, glueball and Wilson-loop correlators; per-measurement MCRG loop averages), with
# the exact parameters and seed in each file's '#' header, and the run logs (.err). Gauge
# configurations are NOT retained; every number in the paper is computed from the streams.
#
# Determinism: the analysis is deterministic. The Monte Carlo updates draw from per-site random
# streams seeded from the header's seed, so the Markov chain does not depend on the thread count; but
# measurement sums are OpenMP reductions whose order depends on the threads (header field 'threads'),
# and -march=native can change floating-point rounding between CPUs. A rerun therefore reproduces the
# results statistically, within the quoted errors, and is not guaranteed bit for bit.
# Note: the header prints wlevel as the smearing level (12 or 24); the program's argument is its
# index in 'levels 2 6 12 24' (2 or 3).
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
CODE="$ROOT/01_code/lattice"
RAW="$ROOT/02_results/lattice_raw"
RES="$ROOT/02_results"
MODE="${1:-check}"
WORK="${WORK:-$(mktemp -d)}"

versions() {
  echo "== versions"
  uname -srm
  gcc --version | head -1 || true
  python3 -c 'import sys, numpy, matplotlib; print("python", sys.version.split()[0], "numpy", numpy.__version__, "matplotlib", matplotlib.__version__)'
}

build() {
  echo "== build (into $WORK)"
  gcc -O3 -march=native -fopenmp -o "$WORK/su3_glueball" "$CODE/su3_glueball.c" -lm
  gcc -O3 -march=native -fopenmp -o "$WORK/su3_mcrg" "$CODE/su3_mcrg.c" -lm
}

# Compare two CSV files numerically: every field equal, or within a relative tolerance of 1e-6.
compare_csv() {
  python3 - "$1" "$2" <<'EOF'
import csv, sys
a, b = (list(csv.reader(open(p))) for p in sys.argv[1:3])
bad = 0
if len(a) != len(b):
    print(f"  row count differs: {len(a)} vs {len(b)}"); sys.exit(1)
for i, (ra, rb) in enumerate(zip(a, b)):
    for x, y in zip(ra, rb):
        try:
            fx, fy = float(x), float(y)
            ok = abs(fx - fy) <= 1e-6 * max(1.0, abs(fx), abs(fy))
        except ValueError:
            ok = x == y
        if not ok:
            bad += 1
            print(f"  row {i}: {x} != {y}")
print("  OK" if bad == 0 else f"  {bad} field(s) differ"); sys.exit(1 if bad else 0)
EOF
}

check() {
  versions
  echo "== input checksums (02_results/lattice_raw/SHA256SUMS)"
  (cd "$RAW" && sha256sum -c --quiet SHA256SUMS) && echo "  OK"
  echo "== glueball analysis (paper Fig. 1, SM N1)"
  python3 "$CODE/analyse_glueball.py" "$WORK" "$RAW"/b570.txt "$RAW"/b585.txt "$RAW"/b600.txt "$RAW"/b620_24.txt
  compare_csv "$RES/glueball_results.csv" "$WORK/glueball_results.csv"
  echo "== MCRG analysis (paper Fig. 2, SM N2)"
  python3 "$CODE/analyse_mcrg.py" "$WORK" "$RAW"/m*.txt
  compare_csv "$RES/mcrg_results.csv" "$WORK/mcrg_results.csv"
  echo "== hopping shift (paper eq. (hopping), SM Q3)"
  python3 "$CODE/hopping_shift.py"
  echo "== expected values"
  echo "  m_G/sqrt(sigma) = 2.49(6), 3.02(19), 3.18(18), 3.53(25) at beta = 5.70, 5.85, 6.00, 6.20"
  echo "  figures: $WORK/glueball_continuum.pdf, $WORK/mcrg_couplings.pdf"
  echo "  (the paper's 18^3 x 24 value at beta = 6.20, 2.74(23), is from b620.txt:"
  echo "   python3 $CODE/analyse_glueball.py <dir> $RAW/b620.txt)"
}

smoke() {
  versions; build
  echo "== smoke runs"
  OMP_NUM_THREADS=2 "$WORK/su3_glueball" 6 8 6.0 20 4 5 1 1 > "$WORK/s_glue.txt" 2> "$WORK/s_glue.err"
  OMP_NUM_THREADS=2 "$WORK/su3_mcrg" 8 6.0 2 20 10 2 1 0,0.5 5 > "$WORK/s_mcrg.txt" 2> "$WORK/s_mcrg.err"
  head -2 "$WORK/s_glue.txt"; head -1 "$WORK/s_mcrg.txt"
  echo "  OK: both programs run; outputs in $WORK"
}

full() {
  versions; build
  echo "== full reruns (parameters from the stored headers; long)"
  cd "$WORK"
  # su3_glueball L T beta ntherm nbins binsize seed wlevel
  ./su3_glueball 10 16 5.70 500 240 50 57   2 > b570.txt    2> b570.err
  ./su3_glueball 12 16 5.85 500 140 50 585  2 > b585.txt    2> b585.err
  ./su3_glueball 14 20 6.00 500 140 50 600  3 > b600.txt    2> b600.err
  ./su3_glueball 18 24 6.20 500  80 50 620  3 > b620.txt    2> b620.err
  ./su3_glueball 24 32 6.20 500  80 50 6202 3 > b620_24.txt 2> b620_24.err
  # su3_mcrg L beta nlev ntherm nmeas nsep seed c-list n0
  ./su3_mcrg 16 5.70 2 300 300 5 161 0,0.25,0.5 20 > m570_16.txt 2> m570_16.err
  ./su3_mcrg 16 6.00 2 300 300 5 162 0,0.25,0.5 20 > m600_16.txt 2> m600_16.err
  ./su3_mcrg 32 5.70 3 300 150 5 571 0,0.25,0.5 5  > m570_32.txt 2> m570_32.err
  ./su3_mcrg 32 5.85 3 300 120 5 585 0,0.25,0.5 5  > m585_32.txt 2> m585_32.err
  ./su3_mcrg 32 6.00 3 300 150 5 601 0,0.25,0.5 5  > m600_32.txt 2> m600_32.err
  python3 "$CODE/analyse_glueball.py" "$WORK" b570.txt b585.txt b600.txt b620_24.txt
  python3 "$CODE/analyse_mcrg.py" "$WORK" m*.txt
  echo "  compare $WORK/*.csv with 02_results/*.csv: agreement within the quoted errors is expected"
}

case "$MODE" in
  check) check ;;
  smoke) smoke ;;
  full)  full ;;
  *) echo "usage: $0 [check|smoke|full]"; exit 2 ;;
esac
