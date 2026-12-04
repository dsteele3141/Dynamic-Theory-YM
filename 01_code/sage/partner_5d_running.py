# Five-dimensional one-loop running of the strong coupling from the mass-axis partners.
# Assertion-hardened (stops at the first failed check). Python 3 + scipy + mpmath.
#
# Setting (paper sec:partners, SM S4). Each 5D colour-triplet Dirac field on the mass axis
# y in [0, L] has a 4D tower of Dirac partners with masses m_k^2 = M^2 + k^2, k = n pi / L,
# i.e. a density L/pi per unit k. Three generations give 12 colour-triplet 5D fields.
# A y-independent gluon couples to each partner diagonally and with full strength.
#
# DT's measure weight w = exp(-K y): gauge invariance makes the gluon vertex carry the same
# weight as the fermion kinetic term, so the unitary map chi = w^(1/2) psi,
# L^2(w dy) -> L^2(dy), removes it from the loop and shifts the chiral masses by +-K/2
# (K = H0/c, negligible). The weight fixes only the gluon normalisation int w dy, which
# goes into the measured coupling. So the partner density is L/pi, not set by 1/K.
#
# Quantity computed: the once-subtracted vacuum polarisation between two physical
# (Euclidean) momenta Q0 < Q, in which the leading power divergence cancels. Only the
# linear high-Q term is universal; the Q^2/M term below M is a local dimension-6 operator
# whose coefficient a bulk counterterm can shift (section 8 cuts the tower at Lambda):
#   1/g^2(Q) - 1/g^2(Q0) = -12 (L/pi) [S(Q) - S(Q0)]      (partner part)
#   S(Q)   = int_0^inf dk  D(Q^2, M^2 + k^2)
#   D(Q^2, m^2) = (1/(4 pi^2)) int_0^1 dx x(1-x) ln(1 + x(1-x) Q^2/m^2)
# Using int_0^inf ln((a^2+k^2)/(b^2+k^2)) dk = pi (a - b):
#   S(Q)   = (1/(4 pi)) int_0^1 dx x(1-x) [sqrt(M^2 + x(1-x) Q^2) - M].
import math
import mpmath as mp
from scipy.integrate import quad

mp.mp.dps = 40
PI = math.pi
NF5 = 12                    # colour-triplet 5D fields, three generations
HBARC = 1.973269804e-16     # GeV m
per_m = 1.0 / HBARC         # 1 m in GeV^-1
ok = 0

def check(cond, msg):
    global ok
    assert cond, "FAILED: " + msg
    ok += 1
    print("  ok:", msg)

def D(Q2, m2):
    """4D one-loop vacuum polarisation per Dirac flavour in the fundamental (subtracted at 0)."""
    f = lambda x: x*(1-x)*mp.log1p(x*(1-x)*Q2/m2)
    return mp.quad(f, [0, 1]) / (4*mp.pi**2)

def S(Q, M):
    """Partner sum per unit (L/pi): int_0^inf dk D(Q^2, M^2+k^2), closed inner integral."""
    Q, M = mp.mpf(Q), mp.mpf(M)
    def f(x):
        u = x*(1-x)*Q**2
        return x*(1-x) * u / (mp.sqrt(M**2 + u) + M)   # = sqrt(M^2+u) - M, no cancellation
    return mp.quad(f, [0, mp.mpf(1)/2, 1]) / (4*mp.pi)

def dinvg2(Q, Q0, M, L):
    """Partner shift of 1/g^2 between Q0 and Q (Q, Q0, M in GeV, L in GeV^-1)."""
    return -NF5 * (mp.mpf(L)/mp.pi) * (S(Q, M) - S(Q0, M))

print("== 1. the 4D kernel D(Q^2, m^2)")
m = mp.mpf(1)
slope = (D(mp.mpf(1e12), m) - D(mp.mpf(1e10), m)) / mp.log(10)   # per ln Q (Q^2 x100)
check(abs(slope - 1/(12*mp.pi**2)) < 1e-6, "large Q: d D / d ln Q = 1/(12 pi^2) (beta0 = 11 - 2 nf/3)")
r = D(mp.mpf('1e-6'), m) / (mp.mpf('1e-6')/(120*mp.pi**2))
check(abs(r - 1) < 1e-5, "small Q: D = Q^2/(120 pi^2 m^2) (Uehling)")

print("== 2. the inner k integral in closed form")
for a, b in ((2.0, 1.0), (5.0, 0.3), (1.0001, 1.0)):
    num, _ = quad(lambda k: math.log((a*a+k*k)/(b*b+k*k)), 0, math.inf, limit=400)
    check(abs(num - PI*(a-b)) < 1e-7*max(1, PI*(a-b)), f"int ln((a^2+k^2)/(b^2+k^2)) dk = pi(a-b), a={a}, b={b}")
for Q, M in ((3.0, 1.0), (0.2, 1.0), (10.0, 0.1)):
    direct = mp.quad(lambda k: D(mp.mpf(Q)**2, mp.mpf(M)**2 + k**2), [0, 1, 10, mp.inf])
    check(abs(direct/S(Q, M) - 1) < 1e-8, f"S(Q,M) closed form = direct double integral, Q={Q}, M={M}")

print("== 3. discrete partner tower -> continuum (Dirichlet k_n = n pi/L, n >= 1)")
def Df(Q2, m2):   # float version of D for the explicit tower sum
    return quad(lambda x: x*(1-x)*math.log1p(x*(1-x)*Q2/m2), 0, 1, epsabs=0, epsrel=1e-13)[0]/(4*PI**2)
Q, M = mp.mpf(3), mp.mpf(1)
for Lv in (20, 80, 320):
    Lm = mp.mpf(Lv)
    N = int(60*float(Q)*Lv/PI)                          # explicit modes up to k = 60 Q
    tower = math.fsum(Df(9.0, 1.0 + (n*PI/Lv)**2) for n in range(1, N+1))
    a = (N + 0.5)*PI/Lv                                 # midpoint tail
    tail = Lv/PI*quad(lambda k: Df(9.0, 1.0 + k*k), a, math.inf, epsrel=1e-11)[0]
    tower = mp.mpf(tower + tail)
    cont = Lm/mp.pi * S(Q, M) - D(Q**2, M**2)/2        # Euler-Maclaurin endpoint term
    rel = abs(tower/cont - 1)
    print(f"    L = {Lv}/M: tower = {mp.nstr(tower, 10)}, (L/pi) S - D(M)/2 = {mp.nstr(cont, 10)}")
    check(rel < 1e-6, f"tower sum matches (L/pi) S to 1e-6 at L = {Lv}/M")

print("== 4. limits of S")
for Q in (1.0, 7.0):
    check(abs(S(Q, 0) / (3*mp.mpf(Q)/512) - 1) < 1e-12, f"M = 0: S = 3Q/512 (linear, power-law running), Q={Q}")
Mbig = mp.mpf(1e4)
for Q in (1.0, 30.0):
    r = S(Q, Mbig) / (mp.mpf(Q)**2/(240*mp.pi*Mbig))
    check(abs(r - 1) < 1e-4, f"Q << M: S = Q^2/(240 pi M), Q={Q}, M=1e4")
print("    so below M: 1/g^2(Q) - 1/g^2(Q0) = -L (Q^2 - Q0^2)/(20 pi^2 M): an L-enhanced")
print("    dimension-6 term (L/M)(DF)^2: each partner decouples, the L-fold sum does not vanish")
c = 12/mp.pi * 1/(240*mp.pi)
check(abs(c - 1/(20*mp.pi**2)) < 1e-30, "12 (L/pi) Q^2/(240 pi M) = L Q^2/(20 pi^2 M)")

print("== 5. DT's measure weight w = exp(-K y)")
K = 2.2e-18 / 2.99792458e8 * HBARC          # H0 ~ 2.2e-18 /s -> K = H0/c in GeV
print(f"    K = H0/c = {K:.2e} GeV; the rescaling chi = w^(1/2) psi shifts chiral masses by K/2")
check(K/2 < 1e-40, "mass shift K/2 < 1e-40 GeV: negligible against any M")
# Unitarity of chi = w^(1/2) psi: <psi,phi>_w = <chi, chi'>; check on two test functions.
Kt, Lt = 0.7, 5.0
p1 = lambda y: math.sin(1.3*y) + 0.2; p2 = lambda y: math.cos(0.4*y)*y
lhs, _ = quad(lambda y: p1(y)*p2(y)*math.exp(-Kt*y), 0, Lt)
rhs, _ = quad(lambda y: (math.exp(-Kt*y/2)*p1(y))*(math.exp(-Kt*y/2)*p2(y)), 0, Lt)
check(abs(lhs - rhs) < 1e-12, "chi = w^(1/2) psi is unitary L^2(w dy) -> L^2(dy)")

print("== 6. DT's scales (alpha_s(M_Z) = 0.118, Q0 = M_Z; SM running omitted)")
a0 = 3.65e7                                  # kg/m^4, x^4 = gamma/a0
L_water = 1000.0/a0 * per_m
L_nuc = 2.3e17/a0 * per_m
MZ = 91.1876
g02 = 4*PI*0.118
print(f"    L(water) = {1000.0/a0:.3g} m = {L_water:.3g} /GeV; L(nuclear) = {2.3e17/a0:.3g} m = {L_nuc:.3g} /GeV")
for name, Lv in (("water", L_water), ("nuclear", L_nuc)):
    for M in (1e3, 1e16):
        dQ2 = 20*PI**2*M/(g02*Lv)            # below-M estimate of Q*^2 - Q0^2
        Qs = math.sqrt(MZ**2 + dQ2)
        # exact: solve 1/g02 + dinvg2(Q*, MZ) = 0 by bisection on [MZ, M]
        f = lambda q: 1/g02 + float(dinvg2(q, MZ, M, Lv))
        lo, hi = MZ, M
        if f(hi) < 0:
            for _ in range(200):
                mid = math.sqrt(lo*hi) if hi/lo > 1.0001 else (lo+hi)/2
                (lo, hi) = (mid, hi) if f(mid) > 0 else (lo, mid)
            Qx = hi
            check(abs(Qx/Qs - 1) < 1e-3 or Qs > 0.1*M,
                  f"{name}, M = {M:.0e} GeV: Landau pole at Q* - M_Z = {Qx-MZ:.3g} GeV (estimate {Qs-MZ:.3g})")
        else:
            print(f"    {name}, M = {M:.0e} GeV: no pole below M")
# decoupling needs |shift| <= eps / g02 up to Q_max:  M >= L (Q^2 - Q0^2) g02/(20 pi^2 eps)
eps, Qmax = 0.01, 1e3
for name, Lv in (("water", L_water), ("nuclear", L_nuc)):
    Mmin = Lv*(Qmax**2 - MZ**2)*g02/(20*PI**2*eps)
    print(f"    {name}: 1% shift up to 1 TeV needs M >= {Mmin:.2g} GeV")
    sh = abs(float(dinvg2(Qmax, MZ, Mmin, Lv))) * g02
    check(abs(sh - eps) < 1e-3*eps, f"{name}: at that M the exact shift is 1% of 1/g^2(M_Z)")
L_old = 1/(2*K)                               # superseded count: weight in the vertex only
print(f"    (superseded count, weight in the vertex only: effective L = 1/(2K) = {L_old:.2g} /GeV)")

print("== 7. bound on the measured coupling (positive bare 1/g^2 at the cutoff Lambda)")
# 1/g^2(Q0) = 1/g^2(Lambda) + 12 (L/pi)(S(Lambda) - S(Q0)) >= 12 (L/pi)(S(Lambda) - S(Q0))
M, Lv = 1e3, L_water
for Lam in (2e3, 1e4):
    bound = 1/float(NF5*Lv/PI*(S(Lam, M) - S(MZ, M)))
    print(f"    water, M = 1 TeV, Lambda = {Lam:.0e} GeV: g^2(M_Z) <= {bound:.2g}")
    check(bound < 1e-9, f"g^2(M_Z) < 1e-9 for Lambda = {Lam:.0e} GeV (screening)")
b1 = 1/float(NF5*Lv/PI*(S(1e4, M) - S(MZ, M))); b10 = 1/float(NF5*10*Lv/PI*(S(1e4, M) - S(MZ, M)))
check(abs(b10/b1 - 0.1) < 1e-12, "the bound scales as 1/L, so on DT's half-line (L -> inf) g^2 -> 0 for any M")

print("== 8. tower cut at the EFT cutoff: only modes with m_k < Lambda propagate")
def S_cut(Q, M, Lam):
    """int_0^kmax dk D(Q^2, M^2+k^2), kmax = sqrt(Lam^2 - M^2)."""
    Q, M, Lam = mp.mpf(Q), mp.mpf(M), mp.mpf(Lam)
    kmax = mp.sqrt(Lam**2 - M**2)
    return mp.quad(lambda k: D(Q**2, M**2 + k**2), [0, kmax/4, kmax])
r0 = S_cut(10, 0, 10) / S(10, 0)
print(f"    M = 0, Q = Lambda: S_cut/S = {mp.nstr(r0, 6)}")
check(0.3 < r0 < 1, "cutting the tower at Lambda changes S(Lambda) by a factor of order 1")
M, Q, Lam = 1e3, 30.0, 1e4
r1 = S_cut(Q, M, Lam) / S(Q, M)
pred = 2/mp.pi*mp.atan(mp.sqrt(Lam**2 - M**2)/M)
check(abs(r1/pred - 1) < 1e-3, f"Q << M: the cut multiplies the Q^2/M term by (2/pi) atan(kmax/M) = {mp.nstr(pred, 5)}")
Lv = L_water
bf = 1/float(NF5*Lv/PI*(S(Lam, M) - S(MZ, M)))
bc = 1/float(NF5*Lv/PI*(S_cut(Lam, M, Lam) - S_cut(MZ, M, Lam)))
print(f"    water, M = 1 TeV, Lambda = 10 TeV: bound {bf:.2g} (full tower), {bc:.2g} (cut tower)")
check(1 <= bc/bf < 5, "the cut tower raises the screening bound by an O(1) factor only")
bc10 = 1/float(NF5*10*Lv/PI*(S_cut(Lam, M, Lam) - S_cut(MZ, M, Lam)))
check(abs(bc10/bc - 0.1) < 1e-12, "with the cut tower the bound still scales as 1/L")

print("== 9. action level: where the gluon kinetic term sits")
# Matter: int dy w [psibar (i gamma^mu D_mu) psi - psibar (gamma5 d_y - M) psi], D_mu = d_mu - i A_mu(x).
# Gauge invariance under y-independent U(x) needs A_mu(x) in D_mu at EVERY y, so the gluon
# couples to the bulk quark at every y with the weight of the kinetic term (full strength).
# chi = w^(1/2) psi: w psibar A psi = chibar A chi, and w psibar d_y phi = chibar (d_y + K/2) chi_phi.
Kt, Lt = 0.7, 5.0
f1 = lambda y: math.sin(1.3*y) + 0.2
f2 = lambda y: math.cos(0.4*y)*y
df2 = lambda y: -0.4*math.sin(0.4*y)*y + math.cos(0.4*y)
lhs, _ = quad(lambda y: math.exp(-Kt*y)*f1(y)*df2(y), 0, Lt)
c1 = lambda y: math.exp(-Kt*y/2)*f1(y); c2 = lambda y: math.exp(-Kt*y/2)*f2(y)
dc2 = lambda y: math.exp(-Kt*y/2)*(df2(y) - Kt/2*f2(y))
rhs, _ = quad(lambda y: c1(y)*(dc2(y) + Kt/2*c2(y)), 0, Lt)
check(abs(lhs - rhs) < 1e-12, "w psibar d_y psi = chibar (d_y + K/2) chi: the weight becomes a mass shift K/2")
# Gauge kinetic term T/4 F^2 with T = (a) L/g5^2 unweighted bulk, (b) (int w dy)/g5^2 weighted bulk,
# (c) 1/gb^2 at the edge. One loop: 1/g4^2(Q0) = T(Lambda) + 12 (L/pi)(S(Lambda) - S(Q0)).
Iw, _ = quad(lambda y: math.exp(-Kt*y), 0, math.inf)
check(abs(Iw - 1/Kt) < 1e-12, "(b) on the half-line int w dy = 1/K: the weighted gauge zero mode is normalisable")
print("    (a) unweighted bulk on the half-line: T = L/g5^2 = infinity, g4 = 0 already at tree level")
M, Lam = 1e3, 1e4
loop = float(NF5*L_water/PI*(S(Lam, M) - S(MZ, M)))
for name, T in (("(a) bulk", L_water/1.0), ("(b) weighted bulk", 1/K), ("(c) edge", 1.0), ("T -> 0", 0.0)):
    g4 = 1/(T + loop)
    check(g4 <= 1/loop, f"{name}: g4^2 = {g4:.2g} <= 1/loop = {1/loop:.2g} for any T >= 0")

print(f"ALL {ok} CHECKS PASSED")
