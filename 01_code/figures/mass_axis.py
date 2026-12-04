"""Schematic figure of the mass axis (manuscript fig:axis).

(a) Profiles along the mass axis y: the zero mode e^{-My}, bound to the edge, and the
    first partner standing waves sin(n pi y / L), spread over the whole axis.
(b) One-loop running of 1/g^2 with and without the partner tower: the standard
    four-dimensional term with beta0 = 7 (truncated theory) plus the partner term of
    eq:5drun, -(12L/pi)[S(Q)-S(Q0)], for an illustrative L = 1/M.
Units M = 1.  Run: python3 mass_axis.py [outdir]
"""
import os
import sys
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

BLUE, ORANGE = "#2a78d6", "#eb6834"   # categorical slots 1, 2 (validated default palette)
INK, MUTED = "#222222", "#777777"

x = np.linspace(0.0, 1.0, 4001)
w = x * (1 - x)


def S(Q, M=1.0):
    """S(Q) of eq:5drun."""
    return np.trapezoid(w * (np.sqrt(M**2 + w * Q**2) - M), x) / (4 * np.pi)


# checks against the limits quoted in the text
assert abs(S(1e4) / (3e4 / 512) - 1) < 1e-3          # Q >> M: S = 3Q/512
assert abs(S(1e-2) / (1e-4 / (240 * np.pi)) - 1) < 1e-3  # Q << M: S = Q^2/(240 pi M)

L, beta0, Q0, g2Q0 = 1.0, 7.0, 0.1, 1.5
Q = np.logspace(np.log10(Q0), 2.3, 400)
af = 1 / g2Q0 + beta0 / (8 * np.pi**2) * np.log(Q / Q0)
part = af - 12 * L / np.pi * (np.array([S(q) for q in Q]) - S(Q0))
assert np.all(np.diff(af) > 0) and part[-1] < 0

plt.rcParams.update({"font.size": 9, "font.family": "serif", "mathtext.fontset": "cm", "axes.edgecolor": MUTED,
                     "axes.labelcolor": INK, "xtick.color": MUTED, "ytick.color": MUTED})
fig, (a1, a2) = plt.subplots(1, 2, figsize=(7.0, 2.7))

# (a) profiles
Ly = 6.0
y = np.linspace(0, Ly, 600)
a1.fill_between(y, np.exp(-y), color=BLUE, alpha=0.18, lw=0)
a1.plot(y, np.exp(-y), color=BLUE, lw=2)
for n, ls in zip((1, 2, 3), ("-", "--", ":")):
    a1.plot(y, 0.55 * np.sin(n * np.pi * y / Ly), color=ORANGE, lw=1.3, ls=ls)
a1.axvline(0, color=INK, lw=2.5)
a1.axhline(0, color=MUTED, lw=0.6)
a1.text(0.35, 1.1, "zero mode $e^{-My}$: the quark,\nbound to the edge", color=INK,
        fontsize=7.5, va="top")
a1.text(2.6, -0.75, "partners $\\sin(n\\pi y/L)$, $n=1,2,3$:\nspread over the whole axis",
        color=INK, fontsize=7.5, va="top")
a1.text(0.08, -1.12, "edge", color=INK, fontsize=7.5)
a1.set_xlim(-0.05, Ly)
a1.set_ylim(-1.2, 1.15)
a1.set_xlabel("mass coordinate $My$")
a1.set_yticks([])
a1.set_xticks([0, 2, 4, 6])
a1.set_title("(a) modes along the mass axis", fontsize=8.5)
for s in ("top", "right", "left"):
    a1.spines[s].set_visible(False)

# (b) running
a2.semilogx(Q, af, color=BLUE, lw=2)
a2.semilogx(Q, part, color=ORANGE, lw=2, ls="--")
a2.axvline(1.0, color=MUTED, lw=0.8, ls=":")
a2.axhline(0, color=MUTED, lw=0.6)
a2.text(1.1, -0.52, "$Q=M$", color=MUTED, fontsize=7.5)
a2.text(9, 1.13, "zero modes only: $\\beta_0=7$,\nasymptotically free", color=INK,
        fontsize=7.5, va="top")
a2.text(14, 0.42, "with partners ($L=1/M$):\nfreedom lost above $M$", color=INK, ha="right",
        fontsize=7.5, va="top")
a2.set_xlim(Q0, Q[-1])
a2.set_ylim(-0.6, 1.25)
a2.set_xlabel("momentum $Q/M$")
a2.set_ylabel("$1/g^2(Q)$")
a2.set_title("(b) one-loop running of the colour coupling", fontsize=8.5)
for s in ("top", "right"):
    a2.spines[s].set_visible(False)

fig.tight_layout()
out = sys.argv[1] if len(sys.argv) > 1 else "."
for ext in ("pdf", "png"):
    fig.savefig(os.path.join(out, "mass_axis." + ext), dpi=200)
print("ok: S checks pass; partner curve crosses zero at Q/M =",
      round(float(Q[np.argmax(part < 0)]), 1))
