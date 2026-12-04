"""Analyse su3_mcrg output: blocked effective couplings and the general Dobrushin criterion.

Usage: python analyse_mcrg.py out_dir m*.txt

For every (Wilson beta, lattice size L, blocking parameter c, level) the Schwinger-Dyson
identities  16 <L_k> = sum_i beta_i <G_ki>  are solved for (beta_0, beta_1, beta_2)
(1x1, 1x2, 2x2 loops; S_eff = -sum_i (beta_i/3) sum_C Re tr U_C), with jackknife errors over
blocks of measurements.

The fitted truncated action is then fed to the general-action theorem
gen_covariance_decay_local (Lean, LGT/General/GenStrongCoupling.lean): each loop term
-(beta_i/3) Re tr U_C has oscillation osc_i = 1.5 |beta_i| (Re tr ranges over [-3/2, 3] on
SU(3)), and the Dobrushin constant is
    alpha = sum_{y != x} tanh(K(x,y)/2),   K(x,y) = sum of osc over loops containing x and y.
alpha < 1 proves exponential decay for that action.  For the pure Wilson action this crude
oscillation bound gives beta < 0.074 (the SU(3)-averaged Lean bound gives the sharper 3/19).
Caveat: the fitted action is a three-loop truncation of the true blocked action.

Writes mcrg_results.csv and mcrg_couplings.pdf/png.
"""
import csv
import itertools
import math
import os
import re
import sys

import numpy as np

A_SQRT_SIGMA = {5.70: 0.394, 5.85: 0.278, 6.00: 0.216}  # a sqrt(sigma) at the Wilson beta
NBLOCK = 10


# ---------------------------------------------------------------- loop geometry (4D)
def loop_links(x, mu, nu, a, b):
    """links of the a x b rectangle with corner x in the (mu, nu) plane, as (site, dir)."""
    def step(p, d, k):
        q = list(p)
        q[d] += k
        return tuple(q)
    out = []
    p = x
    for _ in range(a):
        out.append((p, mu)); p = step(p, mu, 1)
    for _ in range(b):
        out.append((p, nu)); p = step(p, nu, 1)
    for _ in range(a):
        p = step(p, mu, -1); out.append((p, mu))
    for _ in range(b):
        p = step(p, nu, -1); out.append((p, nu))
    return out


def shapes():
    """loop type -> list of (a, b) extents in the (mu, nu) plane (both orientations)."""
    return {0: [(1, 1)], 1: [(1, 2), (2, 1)], 2: [(2, 2)]}


def pair_counts():
    """For the link x = (0, dir 0): for each other link y, the number of loops of each type
    containing both x and y.  Returns dict y -> [n0, n1, n2]."""
    x = ((0, 0, 0, 0), 0)
    cnt = {}
    for t, exts in shapes().items():
        seen = set()
        for mu, nu in itertools.permutations(range(4), 2):
            if mu > nu:
                continue
            for a, b in exts:
                for c in itertools.product(range(-2, 1), repeat=4):
                    links = loop_links(c, mu, nu, a, b)
                    if x not in links:
                        continue
                    key = frozenset(links)
                    if key in seen:
                        continue
                    seen.add(key)
                    for y in set(links):
                        if y != x:
                            cnt.setdefault(y, [0, 0, 0])[t] += 1
    return cnt


PAIRS = pair_counts()


def dobrushin_alpha(beta):
    osc = 1.5 * np.abs(np.asarray(beta))
    return sum(math.tanh(0.5 * float(np.dot(n, osc))) for n in PAIRS.values())


# ---------------------------------------------------------------- data
def read(path):
    head = open(path).readline()
    L = int(re.search(r"L=(\d+)", head).group(1))
    beta = float(re.search(r"beta=([\d.]+)", head).group(1))
    cs = [float(v) for v in re.search(r"c=([\d.,]+)", head).group(1).split(",")]
    rows = {}
    for line in open(path):
        if not line.startswith("S "):
            continue
        f = line.split()
        ic, lev = int(f[2]), int(f[3])
        v = np.array(f[5:], float)
        rows.setdefault((ic, lev), []).append(v)
    return L, beta, cs, {k: np.array(v) for k, v in rows.items()}


def solve(v):
    m = v.mean(axis=0)
    Lk = m[0:3]
    G = m[3:12].reshape(3, 3)
    return np.linalg.solve(G, 16.0 * Lk)


def jackknife(v):
    n = len(v)
    nb = min(NBLOCK, n)
    blocks = np.array_split(np.arange(n), nb)
    full = solve(v)
    reps = np.array([solve(np.delete(v, b, axis=0)) for b in blocks])
    alph = np.array([dobrushin_alpha(r) for r in reps])
    err = np.sqrt((nb - 1) * ((reps - reps.mean(0)) ** 2).mean(0))
    aerr = math.sqrt((nb - 1) * ((alph - alph.mean()) ** 2).mean())
    return full, err, dobrushin_alpha(full), aerr, n


def main():
    out = sys.argv[1]
    os.makedirs(out, exist_ok=True)
    res = []
    for p in sys.argv[2:]:
        L, beta, cs, rows = read(p)
        for (ic, lev), v in sorted(rows.items()):
            if len(v) < 4:
                continue
            b, e, al, ale, n = jackknife(v)
            ell = 2 ** lev * A_SQRT_SIGMA.get(round(beta, 2), float("nan"))
            res.append(dict(beta=beta, L=L, c=cs[ic], lev=lev, n=n, ell_sqrt_sigma=ell,
                            b0=b[0], e0=e[0], b1=b[1], e1=e[1], b2=b[2], e2=e[2],
                            alpha=al, alpha_err=ale))
    with open(os.path.join(out, "mcrg_results.csv"), "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=list(res[0]))
        w.writeheader()
        w.writerows(res)
    print(f"{'beta':>5} {'L':>3} {'c':>5} {'lev':>3} {'n':>4} {'l*sqrt(s)':>9}"
          f" {'beta0':>14} {'beta1':>14} {'beta2':>14} {'alpha':>12}")
    for r in res:
        print(f"{r['beta']:5.2f} {r['L']:3d} {r['c']:5.2f} {r['lev']:3d} {r['n']:4d}"
              f" {r['ell_sqrt_sigma']:9.3f}"
              f" {r['b0']:8.4f}({r['e0']:.4f}) {r['b1']:8.4f}({r['e1']:.4f})"
              f" {r['b2']:8.4f}({r['e2']:.4f}) {r['alpha']:6.3f}({r['alpha_err']:.3f})")
    plot(res, out)


def plot(res, out):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    fig, ax = plt.subplots(1, 2, figsize=(9, 3.6))
    mk = {5.70: "o", 5.85: "s", 6.00: "^"}
    col = {0.0: "#1f77b4", 0.25: "#d62728", 0.5: "#2ca02c"}
    for r in res:
        if r["lev"] == 0:
            continue
        kw = dict(marker=mk.get(round(r["beta"], 2), "x"), color=col.get(r["c"], "k"),
                  ms=5, ls="none", mfc="none" if r["L"] < 32 else None)
        ax[0].errorbar(r["ell_sqrt_sigma"], r["b0"], yerr=r["e0"], **kw)
        ax[1].errorbar(r["ell_sqrt_sigma"], r["alpha"], yerr=r["alpha_err"], **kw)
    ax[0].axhspan(-1, 3 / 19, color="0.9", zorder=0)
    ax[0].set_ylim(bottom=min(-0.05, min(r["b0"] for r in res) - 0.05))
    ax[0].set_ylim(top=max(r["b0"] for r in res if r["lev"] > 0) + 0.3)
    ax[0].set_xlabel(r"$\ell\sqrt{\sigma}$"); ax[0].set_ylabel(r"blocked $\beta_{1\times1}$")
    ax[1].axhline(1, color="k", lw=0.8)
    ax[1].set_xlabel(r"$\ell\sqrt{\sigma}$"); ax[1].set_ylabel(r"Dobrushin $\alpha$")
    ax[1].set_yscale("log")
    ax[0].set_title("(a) blocked plaquette coupling", fontsize=10)
    ax[1].set_title("(b) Dobrushin constant", fontsize=10)
    for a in ax:
        a.set_xscale("log")
    from matplotlib.lines import Line2D
    h = [Line2D([], [], marker="o", color=c, ls="none", label=f"c={k}") for k, c in col.items()]
    ax[1].legend(handles=h, fontsize=8, frameon=False)
    fig.tight_layout()
    for ext in ("pdf", "png"):
        fig.savefig(os.path.join(out, f"mcrg_couplings.{ext}"), dpi=150)


if __name__ == "__main__":
    main()
