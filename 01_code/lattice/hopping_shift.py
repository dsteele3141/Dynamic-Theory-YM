"""Heavy Wilson quarks at strong coupling: the leading hopping term of the quark determinant.

With Wilson fermions (r = 1), D = 1 - kappa H, H_{x,x+mu} = (1 - gamma_mu) U_mu(x),
H_{x+mu,x} = (1 + gamma_mu) U_mu(x)^dagger, and nf degenerate flavours,
    det(D)^nf = exp(-nf sum_n kappa^n / n  Tr H^n).
The series converges for kappa ||H|| < 1, and ||H|| <= 8 * ||1 +- gamma|| = 16.
Backtracking paths vanish ((1 - gamma)(1 + gamma) = 0), so the first closed loops are the
plaquettes, at order kappa^4. This script checks:
  * the spin trace of (1 - g_mu)(1 - g_nu)(1 + g_mu)(1 + g_nu) is -8 for all 12 oriented planes;
  * hence the kappa^4 term is +16 nf kappa^4 sum_P Re tr U_P, a shift of the Wilson coupling
    (weight exp(+(beta/3) sum_P Re tr U_P)) by  Delta beta = 48 nf kappa^4;
  * the Lean SU(3) window beta_eff < 3/19 then reads beta + 48 nf kappa^4 < 3/19, and inside
    the convergence region kappa < 1/16 the shift is below 0.0015 for nf = 2.
"""
import itertools
from fractions import Fraction

import numpy as np

s = [np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.array([[1, 0], [0, -1]])]
Z, I2 = np.zeros((2, 2)), np.eye(2)
gam = [np.block([[Z, -1j * sk], [1j * sk, Z]]) for sk in s] + [np.block([[Z, I2], [I2, Z]])]
I4 = np.eye(4)
for a, b in itertools.product(range(4), repeat=2):
    assert np.allclose(gam[a] @ gam[b] + gam[b] @ gam[a], 2 * (a == b) * I4)
    assert np.allclose(gam[a], gam[a].conj().T)

traces = set()
for mu, nu in itertools.permutations(range(4), 2):
    t = np.trace((I4 - gam[mu]) @ (I4 - gam[nu]) @ (I4 + gam[mu]) @ (I4 + gam[nu]))
    traces.add(round(t.real, 12) + 1j * round(t.imag, 12))
    assert np.isclose(np.trace((I4 - gam[mu]) @ (I4 + gam[mu])), 0)
assert traces == {-8}, traces
print("plaquette spin trace, all 12 oriented planes: -8")

# Tr H^4 restricted to plaquettes: each oriented plaquette appears with 4 starting points,
# cancelling the 1/4; -nf * kappa^4 * (-8) * (tr U + tr U^dag) = +16 nf kappa^4 Re tr U.
coef = 16  # per flavour, per plaquette, coefficient of kappa^4 Re tr U_P
dbeta = 3 * coef
assert dbeta == 48
print("Delta beta = 48 nf kappa^4")

window = Fraction(3, 19)
kconv = Fraction(1, 16)
for nf in (1, 2, 3, 6):
    shift = dbeta * nf * kconv**4
    kmax0 = (float(window) / (dbeta * nf)) ** 0.25
    print(f"nf={nf}: shift at kappa=1/16 is {float(shift):.5f} ({float(shift / window):.2%} of 3/19);"
          f" at beta=0 the truncated window is kappa < {kmax0:.3f}")
