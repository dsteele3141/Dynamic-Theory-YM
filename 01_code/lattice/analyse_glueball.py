"""Analyse su3_glueball.c output: 0++ glueball mass and string tension, with jackknife errors,
and plot against the published SU(3) data of Athenodorou & Teper (JHEP 11 (2020) 172).

usage: python analyse_glueball.py out_dir run1.txt [run2.txt ...]
Writes out_dir/glueball_results.csv, out_dir/glueball_continuum.pdf/.png and prints a summary.
"""
import os
import sys

import numpy as np


def parse(path):
    head, bins, cur = {}, [], None
    for line in open(path):
        if line.startswith("# su3_glueball"):
            for tok in line.split()[2:]:
                k, v = tok.split("=")
                head[k] = float(v)
            continue
        if line.startswith("#") or not line.strip():
            continue
        f = line.split()
        if f[0] == "B":
            cur = {"plaq": float(f[2]), "M": {}, "C": {}, "W": {}}
            bins.append(cur)
        elif f[0] == "M":
            cur["M"][int(f[1])] = float(f[2])
        elif f[0] == "C":
            cur["C"][(int(f[1]), int(f[2]), int(f[3]))] = float(f[4])
        elif f[0] == "W":
            cur["W"][(int(f[1]), int(f[2]))] = float(f[3])
    L, T = int(head["L"]), int(head["T"])
    nk, tc, rmax, tmax = 4, T // 2, L // 2, T // 2
    nb = len(bins)
    plaq = np.array([b["plaq"] for b in bins])
    M = np.array([[b["M"][k] for k in range(nk)] for b in bins])
    C = np.zeros((nb, nk, nk, tc + 1))
    for i, b in enumerate(bins):
        for (k, l, t), v in b["C"].items():
            C[i, k, l, t] = v
    W = np.zeros((nb, rmax, tmax))
    for i, b in enumerate(bins):
        for (r, t), v in b["W"].items():
            W[i, r - 1, t - 1] = v
    return head, plaq, M, C, W


def jack(data):
    """jackknife resamples (leave-one-bin-out means) along axis 0"""
    n = data.shape[0]
    tot = data.sum(axis=0)
    return (tot[None] - data) / (n - 1)


def jerr(samples):
    n = samples.shape[0]
    return np.sqrt((n - 1) * np.mean((samples - samples.mean(axis=0)) ** 2, axis=0))


def glueball(M, C, tfit):
    """variational 0++ mass: GEVP at (t0, t) = (0, 1) on the connected correlator matrix,
    then the effective mass of the optimal operator between tfit and tfit + 1."""
    Mj, Cj = jack(M), jack(C)
    Mm, Cm = M.mean(0), C.mean(0)

    def conn(Mx, Cx):
        c = Cx - Mx[:, None, None] * Mx[None, :, None]
        return 0.5 * (c + c.transpose(1, 0, 2))

    c0 = conn(Mm, Cm)
    # GEVP C(1) v = lam C(0) v via Cholesky of C(0)
    Lc = np.linalg.cholesky(c0[:, :, 0])
    Li = np.linalg.inv(Lc)
    A = Li @ c0[:, :, 1] @ Li.T
    w, u = np.linalg.eigh(A)
    v = Li.T @ u[:, -1]

    def meff(Mx, Cx):
        c = conn(Mx, Cx)
        proj = np.einsum("k,klt,l->t", v, c, v)
        with np.errstate(invalid="ignore", divide="ignore"):
            return np.log(proj[:-1] / proj[1:]), proj

    m0, p0 = meff(Mm, Cm)
    ms = np.array([meff(Mj[i], Cj[i])[0] for i in range(len(Mj))])
    return m0, jerr(ms), m0[tfit], jerr(ms)[tfit]


def string_tension(W, tstar, rmin=2):
    """V(r) = ln W(r,t*)/W(r,t*+1); Cornell fit V0 + sigma r - e/r over r >= rmin"""
    Wj = jack(W)
    Wm = W.mean(0)
    rmax = W.shape[1]
    r = np.arange(1, rmax + 1)

    def pot(Wx):
        return np.log(Wx[:, tstar - 1] / Wx[:, tstar])

    def fit(Vr, wts):
        sel = r >= rmin
        X = np.stack([np.ones(sel.sum()), r[sel], -1.0 / r[sel]], axis=1)
        sw = np.sqrt(wts[sel])
        coef, *_ = np.linalg.lstsq(X * sw[:, None], Vr[sel] * sw, rcond=None)
        return coef

    V0 = pot(Wm)
    Vs = np.array([pot(Wj[i]) for i in range(len(Wj))])
    dV = jerr(Vs)
    wts = 1.0 / dV**2
    c0 = fit(V0, wts)
    cs = np.array([fit(Vs[i], wts) for i in range(len(Vs))])
    return V0, dV, c0[1], jerr(cs)[1], cs[:, 1]


def main():
    out = sys.argv[1]
    runs = sys.argv[2:]
    here = os.path.dirname(os.path.abspath(__file__))
    rows = []
    for path in runs:
        head, plaq, M, C, W = parse(path)
        beta, L, T = head["beta"], int(head["L"]), int(head["T"])
        nb = len(plaq)
        meffs, dmeffs, _, _ = glueball(M, C, 1)
        # fit times at roughly fixed physical time: t*a*sqrt(sigma) ~ 0.4-0.6 (glueball), ~0.8 (potential)
        kb = round(beta * 1000)
        tfit = int(os.environ.get("TFIT_%d" % kb, {5700: 1, 5850: 2, 6000: 2, 6200: 3}.get(kb, 1)))
        tstar = int(os.environ.get("TSTAR_%d" % kb, {5700: 2, 5850: 3, 6000: 4, 6200: 5}.get(kb, 3)))
        _, _, am, dam = glueball(M, C, tfit)
        V, dV, sig, dsig, sigs = string_tension(W, tstar)
        # jackknife the ratio m/sqrt(sigma) with both from the same bins
        Mj, Cj = jack(M), jack(C)
        ams = np.array([glueball(M[np.arange(nb) != i], C[np.arange(nb) != i], tfit)[2] for i in range(nb)])
        ratio = am / np.sqrt(sig)
        ratios = ams / np.sqrt(sigs)
        dratio = jerr(ratios)
        print(f"beta={beta} {L}^3x{T} bins={nb} plaq={plaq.mean():.6f}({jerr(jack(plaq)):.6f})")
        print("  am_eff(t):", " ".join(f"{m:.3f}({d:.3f})" for m, d in zip(meffs[:5], dmeffs[:5])))
        print("  V(r):", " ".join(f"{x:.4f}({d:.4f})" for x, d in zip(V, dV)))
        print(f"  tfit={tfit} am_G={am:.4f}({dam:.4f})  tstar={tstar} a^2 sigma={sig:.5f}({dsig:.5f})"
              f"  a sqrt(sigma)={np.sqrt(sig):.4f}  m_G/sqrt(sigma)={ratio:.3f}({dratio:.3f})")
        rows.append((beta, L, T, nb, plaq.mean(), jerr(jack(plaq)), np.sqrt(sig), dsig / (2 * np.sqrt(sig)),
                     am, dam, ratio, dratio))
    with open(os.path.join(out, "glueball_results.csv"), "w") as f:
        f.write("beta,L,T,bins,plaq,plaq_err,a_sqrt_sigma,a_sqrt_sigma_err,am_G,am_G_err,mG_over_sqrt_sigma,err\n")
        for r in rows:
            f.write(",".join(str(x) if isinstance(x, int) else f"{x:.6g}" for x in r) + "\n")

    lines = [l.strip() for l in open(os.path.join(here, "athenodorou_teper_2020.csv")) if not l.startswith("#")]
    names = lines[0].split(",")
    vals = [l.split(",") for l in lines[1:] if l]
    at = {n: np.array([float(v[i]) for v in vals]) for i, n in enumerate(names) if n != "lattice"}
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    plt.rcParams.update({"font.size": 9, "font.family": "serif"})
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.0, 2.9))
    # (a) lattice units against beta: the gap closes in lattice units
    b_at, am_at, as_at = at["beta"], at["am_G"], at["a_sqrt_sigma"]
    ax1.axvspan(0, 3 / 19, color="0.8", lw=0)
    ax1.text(0.2, 1.62, "proved\n$\\beta<3/19$", fontsize=7, va="top")
    ax1.errorbar(b_at, am_at, at["am_G_err"], fmt="s", mfc="none", color="C0", ms=4, label="$am_G$, AT 2020")
    ax1.errorbar(b_at, as_at, at["a_sqrt_sigma_err"], fmt="^", mfc="none", color="C1", ms=4,
                 label="$a\\sqrt{\\sigma}$, AT 2020")
    if rows:
        R = np.array(rows)
        ax1.errorbar(R[:, 0], R[:, 8], R[:, 9], fmt="s", color="C0", ms=4, label="$am_G$, this work")
        ax1.errorbar(R[:, 0], R[:, 6], R[:, 7], fmt="^", color="C1", ms=4, label="$a\\sqrt{\\sigma}$, this work")
    ax1.set_xlim(0, 6.7)
    ax1.set_ylim(0, 1.7)
    ax1.set_xlabel("Wilson coupling $\\beta = 6/g^2$")
    ax1.set_ylabel("lattice units")
    ax1.legend(fontsize=6.5, loc="center", bbox_to_anchor=(0.45, 0.45), frameon=False)
    ax1.set_title("(a) mass gap and string tension in lattice units", fontsize=8.5)
    # (b) physical ratio against a^2 sigma: constant as the mesh goes to zero
    x_at = as_at**2
    y_at = am_at / as_at
    dy_at = y_at * np.sqrt((at["am_G_err"] / am_at) ** 2 + (at["a_sqrt_sigma_err"] / as_at) ** 2)
    ax2.axhspan(3.405 - 0.021, 3.405 + 0.021, color="C2", alpha=0.3, lw=0)
    ax2.errorbar(x_at, y_at, dy_at, fmt="s", mfc="none", color="C0", ms=4, label="AT 2020")
    ax2.errorbar([0], [3.405], [0.021], fmt="*", color="C2", ms=8, label="AT 2020 continuum")
    if rows:
        ax2.errorbar(R[:, 6] ** 2, R[:, 10], R[:, 11], fmt="o", color="C3", ms=4, label="this work")
    ax2.set_xlim(-0.005, 0.175)
    ax2.set_ylim(0, 4.5)
    ax2.set_xlabel("$a^2\\sigma$  (mesh$^2$, physical units)")
    ax2.set_ylabel("$m_G/\\sqrt{\\sigma}$")
    ax2.legend(fontsize=6.5, loc="lower right", frameon=False)
    ax2.set_title("(b) gap in physical units as the mesh $\\to 0$", fontsize=8.5)
    fig.tight_layout()
    for ext in ("pdf", "png"):
        fig.savefig(os.path.join(out, "glueball_continuum." + ext), dpi=200)


if __name__ == "__main__":
    main()
