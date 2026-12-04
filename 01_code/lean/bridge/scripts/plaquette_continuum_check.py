# Numerical check of (P1), the classical continuum step behind wilson_beta_matching.
# Smooth SU(3) connection A_mu(x) (anti-Hermitian, traceless), links as path-ordered
# exponentials (fine stepping), plaquette in YM's orientation
#   U_p = U(x,mu) U(x+a mu,nu) U(x+a nu,mu)^-1 U(x,nu)^-1,
# compared with exp(a^2 F_{mu nu}) at the plaquette centre, F = dA - dA + [A,A].
import numpy as np, scipy.linalg as sl
rng = np.random.default_rng(2026)
lam = [np.array(m, dtype=complex) for m in (
 [[0,1,0],[1,0,0],[0,0,0]], [[0,-1j,0],[1j,0,0],[0,0,0]], [[1,0,0],[0,-1,0],[0,0,0]],
 [[0,0,1],[0,0,0],[1,0,0]], [[0,0,-1j],[0,0,0],[1j,0,0]], [[0,0,0],[0,0,1],[0,1,0]],
 [[0,0,0],[0,0,-1j],[0,1j,0]], np.diag([1,1,-2])/np.sqrt(3))]
gen = [1j*l/2 for l in lam]                       # anti-Hermitian generators
al  = rng.normal(size=(4,8)); be = rng.normal(size=(4,8,4)); ph = rng.uniform(0,6.3,size=(4,8,4))
def A(mu, x):
    c = al[mu] + (be[mu] * np.sin(x[None,:] + ph[mu])).sum(axis=1)
    return sum(c[b]*gen[b] for b in range(8))
def dA(mu, nu, x):                                # d_nu A_mu
    c = be[mu][:,nu] * np.cos(x[nu] + ph[mu][:,nu])
    return sum(c[b]*gen[b] for b in range(8))
def F(mu, nu, x):
    return dA(nu,mu,x) - dA(mu,nu,x) + A(mu,x)@A(nu,x) - A(nu,x)@A(mu,x)
def link(x, mu, a, n=400):
    e = np.eye(4)[mu]; h = a/n; U = np.eye(3, dtype=complex)
    for k in range(n):
        U = U @ sl.expm(h*A(mu, x + (k+0.5)*h*e))
    return U
x0 = rng.uniform(-1,1,size=4); mu, nu = 0, 2
print("a        |log U_p - a^2 F|/(a^2|F|)   |W - D|/|D|   (W = 1-Re tr U_p/3, D = -a^4 tr F^2/6)")
prev = None; rows = []
for a in [0.4, 0.2, 0.1, 0.05]:
    em, en = np.eye(4)[mu], np.eye(4)[nu]
    Up = link(x0,mu,a) @ link(x0+a*em,nu,a) @ np.linalg.inv(link(x0+a*en,mu,a)) @ np.linalg.inv(link(x0,nu,a))
    xc = x0 + a*(em+en)/2; Fc = F(mu,nu,xc)
    r1 = np.linalg.norm(sl.logm(Up) - a**2*Fc)/(a**2*np.linalg.norm(Fc))
    W = 1 - np.trace(Up).real/3; D = -(a**4)*np.trace(Fc@Fc).real/6
    r2 = abs(W - D)/abs(D)
    rows.append((a, r1, r2)); print("%-8g %-30.3e %.3e" % (a, r1, r2))
# (P1) as stated: log U_p = a^2 F + O(a^3), so the relative log error falls like a
# (factor ~2 per halving); the action density W - D is O(a^6), relative O(a^2) (factor ~4).
ratios = [(rows[i][1]/rows[i+1][1], rows[i][2]/rows[i+1][2]) for i in range(len(rows)-1)]
print("ratios per halving:", [("%.2f" % p, "%.2f" % q) for p, q in ratios])
assert all(1.8 < p < 2.3 and 3.5 < q < 5.0 for p, q in ratios[1:]), "unexpected rates"
assert rows[-1][1] < 0.1 and rows[-1][2] < 2e-3
print("ALL ASSERTIONS PASSED")
