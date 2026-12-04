# The Yukawa and Higgs sector beyond tree level: mass-axis partners and the truncation.
# Assertion-hardened (stops at the first failed check). Python 3 + sympy + mpmath + scipy.
#
# Setting: GR-SM action (21). Each chiral SM fermion is a 5D Dirac field on the mass axis
# y >= 0 (native mass M, common to all fields); the Higgs doublet H(x) is 4D, independent
# of y, and couples uniformly to the y-integrated current y_t Qbar(1) H~ P_R U(2). With the
# truncation ansatz (Q20) only the zero modes remain; without it, each field has a tower
# of Dirac partners, m_n^2 = M^2 + (n pi / L)^2 on an axis of length L (L = oo: half-line).
#
#  1. Profiles: the Yukawa overlap is diagonal in partner level (zero mode <-> zero mode,
#     partner n <-> partner n of the other field), as GR-SM states for the tree level.
#  2. Spectrum of one level: doublet D_n + singlet S_n, Dirac mass m, Yukawa mixing only
#     D_L S_R; det of the mass matrix is v-independent -> no h->gg, h->gamma gamma shift
#     at leading order; zero-mode top couplings unchanged.
#  3. Higgs self-energy of one level (exact one loop, masses m): the subtracted kernel;
#     massless limit = the zero-mode top; decoupling ~ Q^2/m^2; tower sum linear in Q.
#  4. With the truncation: DT's field content (anomaly-fixed hypercharges) gives the SM's
#     one-loop beta functions for g_i, y_t and lambda.
#  5. Without it: one-loop leading-log running above M with N(Q) open levels: y_t and
#     lambda break down just above M (L-enhanced); on the half-line at M itself.
#  6. Below M: the T parameter of the tower (L-enhanced, dimension six).
import math
import sympy as sp
import mpmath as mp
import numpy as np
from scipy.integrate import solve_ivp, quad
from scipy.optimize import brentq

mp.mp.dps = 30
PI = math.pi
ok = 0

def check(cond, msg):
    global ok
    assert cond, "FAILED: " + msg
    ok += 1
    print("  ok:", msg)

# ---------------------------------------------------------------------------------------
print("== 1. profiles: the Yukawa overlap is diagonal in partner level")
y, M, k, kp, m = sp.symbols('y M k kp m', positive=True)
# Field 1 (doublet, keeps psi_L at the edge): D1 = d/dy + M, D1 f_L = m f_R, D1^+ f_R = m f_L,
# edge condition f_R(0) = 0.  Field 2 (singlet, keeps psi_R): native mass of opposite sign so
# that its zero mode has the same profile (GR-SM: "edge conditions whose zero modes have the
# same profile"): D2 = d/dy - M, D2 f_L = m f_R, D2^+ f_R = m f_L, edge condition f_L(0) = 0.
f = sp.Function('f')
D1  = lambda g: sp.diff(g, y) + M*g
D1d = lambda g: -sp.diff(g, y) + M*g
D2  = lambda g: sp.diff(g, y) - M*g
D2d = lambda g: -sp.diff(g, y) - M*g
op1 = sp.simplify(D1d(D1(f(y))))         # acts on field 1's L profiles
op2 = sp.simplify(D2(D2d(f(y))))         # acts on field 2's R profiles
check(sp.simplify(op1 - op2) == 0 and sp.simplify(op1 - (-sp.diff(f(y), y, 2) + M**2*f(y))) == 0,
      "field-1 L profiles and field-2 R profiles obey the same operator -d^2/dy^2 + M^2")
# edge conditions: field 1: f_R(0)=0 <=> (D1 f_L)(0)=0 <=> f_L'(0) = -M f_L(0);
#                  field 2: f_L(0)=0 <=> (D2^+ f_R)(0)=0 <=> f_R'(0) = -M f_R(0).
z0 = sp.exp(-M*y)
fk = sp.cos(k*y) - (M/k)*sp.sin(k*y)                    # continuum, Robin f'(0) = -M f(0)
for g, name in ((z0, "zero mode"), (fk, "partner k")):
    check(sp.simplify((sp.diff(g, y) + M*g).subs(y, 0)) == 0, f"{name} obeys f'(0) = -M f(0) (both fields)")
    check(sp.simplify(-sp.diff(g, y, 2) + M**2*g - (0 if g == z0 else (M**2+k**2))*g) == 0,
          f"{name} is an eigenfunction, m^2 = {'0' if g == z0 else 'M^2 + k^2'}")
check(sp.simplify(sp.integrate(z0*fk, (y, 0, sp.oo), conds='none')) == 0,
      "zero mode of one field is orthogonal to every partner of the other: no zero-partner Yukawa")
# same operator + same edge condition => same orthonormal set => overlap = delta(k - k').
Mv = 1.0
# Parseval check: the Fourier-type transform with kernel fk is unitary on the complement of z0
gfun = lambda yy: mp.exp(-(yy-3)**2)                     # a test function
c0 = mp.quad(lambda yy: gfun(yy)*mp.exp(-Mv*yy), [0, mp.inf]) * mp.sqrt(2*Mv)
def ck(K):
    nrm = mp.sqrt(2/mp.pi) * K / mp.sqrt(K**2 + Mv**2)
    return nrm * mp.quad(lambda yy: gfun(yy)*(mp.cos(K*yy) - (Mv/K)*mp.sin(K*yy)), [0, 3, 8, mp.inf])
tot = c0**2 + mp.quad(lambda K: ck(K)**2, [0, 1, 4, 12])
nrm = mp.quad(lambda yy: gfun(yy)**2, [0, mp.inf])
check(abs(tot/nrm - 1) < 1e-6, "completeness: zero mode + normalised partners resolve a test profile (Parseval)")
# mismatched native masses: overlap of zero modes is not 1 and partners mix (GR-SM step P2)
M1, M2 = sp.symbols('M1 M2', positive=True)
ov = sp.integrate(sp.sqrt(2*M1)*sp.exp(-M1*y)*sp.sqrt(2*M2)*(sp.cos(k*y)-(M2/k)*sp.sin(k*y)),
                  (y, 0, sp.oo), conds='none')
check(sp.simplify(ov.subs(M2, M1)) == 0 and sp.simplify(ov) != 0,
      "for M1 != M2 the zero-partner overlap is non-zero (vanishes at M1 = M2)")

# ---------------------------------------------------------------------------------------
print("== 2. one partner level: spectrum and Higgs couplings")
a, mm, vv = sp.symbols('a m v', positive=True)
# basis L: (D_uL, S_L), R: (D_uR, S_R); D_L S_R Yukawa a = y_t v / sqrt 2, no D_R S_L term
Mu = sp.Matrix([[mm, a], [0, mm]])
check(sp.simplify(Mu.det() - mm**2) == 0, "det of the level's mass matrix = m^2, independent of v")
ev = sorted(sp.Matrix(Mu*Mu.T).eigenvals().keys(), key=lambda e: e.subs({mm: 2, a: 1}))
check(sp.simplify(ev[0]*ev[1] - mm**4) == 0, "mass eigenvalues m_1 m_2 = m^2 (split by the mixing)")
# low-energy theorem: h->gg amplitude ~ sum_i (dm_i/dv)/m_i A(tau_i) -> d ln det / dv = 0
def A12(tau):      # spin-1/2 loop function, normalised A -> 1 for heavy fermions (tau = mh^2/4m^2)
    if tau <= 1:
        fz = math.asin(math.sqrt(tau))**2
    else:
        raise ValueError
    return 1.5*(tau + (tau - 1)*fz)/tau**2
mh, vev, yt0 = 125.25, 246.22, 0.94
for mpv in (1000.0, 5000.0):
    def masses(vx):
        A = yt0*vx/math.sqrt(2)
        s = np.linalg.svd(np.array([[mpv, A], [0, mpv]]), compute_uv=False)
        return s
    h = 1e-3
    s0, sp_, sm_ = masses(vev), masses(vev + h), masses(vev - h)
    amp = sum(((sp_[i]-sm_[i])/(2*h))/s0[i] * A12(mh**2/(4*s0[i]**2)) for i in range(2))
    top = (1/vev) * A12(mh**2/(4*172.57**2))
    check(abs(amp/top) < 1e-3, f"h->gg from a level at m = {mpv:.0f} GeV is < 1e-3 of the top's ({amp/top:.1e})")
print("     zero-mode top: Yukawa and gauge couplings unchanged (no zero-partner overlap, section 1)")

# ---------------------------------------------------------------------------------------
print("== 3. Higgs self-energy of one level (exact one loop)")
# Vertex y phi psibar_1 P_R psi_2 + h.c., both Dirac masses m: tr[P_R (k+m) P_L (k+p+m)]
# = 2 k.(k+p) (mass terms drop by chirality), so Sigma = N_c y^2 [2A(m) + (2m^2 - p^2) B(p^2)].
# Euclidean Q^2 = -p^2. Once-subtracted wave-function kernel (Delta and ln mu cancel):
#   G(Q, m) = (1 + 2 m^2/Q^2) int_0^1 ln(1 + x(1-x) Q^2/m^2) dx,  d/dlnQ -> 2 per level.
# The zero mode (m = 0) has G = ln Q^2 + const: the same normalisation (top's 3 y_t^2 in gamma_H).
kk = sp.symbols('kk')
pp, mq = sp.symbols('p m')
check(sp.simplify(2*kk*(kk+pp) - ((kk**2-mq**2) + ((kk+pp)**2-mq**2) + 2*mq**2 - pp**2)) == 0,
      "2k.(k+p) = (k^2-m^2) + ((k+p)^2-m^2) + 2m^2 - p^2 (1D stand-in for the 4-vector identity)")
def G(Q, m):
    Q, m = mp.mpf(Q), mp.mpf(m)
    r = Q**2/m**2
    return (1 + 2/r) * mp.quad(lambda x: mp.log1p(x*(1-x)*r), [0, 0.5, 1])
def neff(Q, m):    # effective number of 'open' levels contributed: (1/2) dG/dlnQ, in [0, 1]
    h = mp.mpf('1e-6')
    return (G(Q*mp.e**h, m) - G(Q*mp.e**(-h), m)) / (4*h)
check(abs(neff(1e6, 1) - 1) < 1e-4, "Q >> m: a level contributes exactly as the zero-mode top")
check(abs(neff(1e-3, 1) / (mp.mpf(1e-6)*mp.mpf(2)/15) - 1) < 1e-3,
      "Q << m: decoupling, n_eff = (2/15) Q^2/m^2 (dimension six)")
# tower: N_eff(Q) = (L/pi) int_0^oo dk n_eff(Q, sqrt(M^2+k^2)); at M = 0 it is c Q L/pi
c_lin = mp.quad(lambda u: neff(1, u), [0, 0.25, 1, 4, 20]) + mp.mpf(2)/(15*20)   # tail (2/15)/u^2
check(abs(neff(1, 20)/(mp.mpf(2)/(15*400)) - 1) < 0.01, "tail beyond u = 20 is (2/15)/u^2 to 1%")
print(f"     linear coefficient: exact c = {float(c_lin):.4f}, step approximation 1")
check(0.2 < c_lin < 1.5, "tower sum is linear in Q above M with an O(1) coefficient (step approx. good to O(1))")
C_LIN = float(c_lin)

# ---------------------------------------------------------------------------------------
print("== 4. with the truncation: the SM one-loop beta functions from DT's field content")
F = sp.Rational
# Weyl fermions per generation, left-handed basis: (SU3 dim, SU2 dim, Y). Hypercharges are
# DT's anomaly-fixed values (Electroweak.lean anomaly_free_three), Y_Q = 1/(2 Nc) etc.
Nc = 3
YQ = F(1, 2*Nc); Yu = -(F(1, 2) + F(1, 2*Nc)); Yd = F(1, 2) - F(1, 2*Nc); YL = F(-1, 2); Ye = F(1)
weyl = [(3, 2, YQ), (3, 1, Yu), (3, 1, Yd), (1, 2, YL), (1, 1, Ye)]
YH = F(1, 2)                                       # fixed by invariance of Qbar H~ t_R: Y_H = Y_t - Y_Q
check(YH == (-Yu) - YQ, "Higgs hypercharge 1/2 is fixed by the top Yukawa with DT's Y_Q, Y_t")
T3 = {1: 0, 3: F(1, 2)}; T2 = {1: 0, 2: F(1, 2)}
def bcoef(ngen=3, nlev=0):
    nW = ngen*(1 + 2*nlev)                          # each open level adds both hands of each field
    b3 = -11 + F(2, 3)*nW*sum(T3[c]*d for c, d, Y in weyl)
    b2 = -F(22, 3) + F(2, 3)*nW*sum(T2[d]*c for c, d, Y in weyl) + F(1, 3)*F(1, 2)
    b1 = F(2, 3)*nW*sum(c*d*Y**2 for c, d, Y in weyl) + F(1, 3)*2*YH**2
    return b3, b2, b1
b3, b2, b1 = bcoef()
check((b3, b2, b1) == (-7, -F(19, 6), F(41, 6)), "gauge: b3 = -7, b2 = -19/6, b1 = 41/6 (as Electroweak.lean)")
db = [x - y_ for x, y_ in zip(bcoef(nlev=1), bcoef())]
check(db == [8, 8, F(40, 3)], "each open partner level adds (8, 8, 40/3) to (b3, b2, b1)")
# top Yukawa: 16pi^2 beta = y [ (3/2) y^2 + gamma_H(Yuk) - 3 sum_i g_i^2 (C_i(Q) + C_i(t)) ]
CQ3, Ct3, CQ2, Ct2 = F(4, 3), F(4, 3), F(3, 4), 0
Yt = -Yu
c3, c2, c1 = 3*(CQ3 + Ct3), 3*(CQ2 + Ct2), 3*(YQ**2 + Yt**2)
check((c3, c2, c1) == (8, F(9, 4), F(17, 12)), "y_t gauge terms 8 g3^2, 9/4 g2^2, 17/12 g'^2 from DT's charges")
gH = Nc                                            # Higgs wave function from the top loop: Nc y_t^2
check(F(3, 2) + gH == F(9, 2), "y_t self-coupling term 9/2 = 3/2 (fermion legs, vertex) + 3 (Higgs leg)")
# Higgs quartic V = lambda (H^+H)^2: 16pi^2 beta = 24 l^2 + 4 l gamma_H - 2 Nc y^4 - 12 l sum g^2 C_i(H) + gauge^4
CH2, CH1 = F(3, 4), YH**2
check((12*CH2, 12*CH1) == (9, 3), "lambda gauge terms -9 g2^2 lambda, -3 g'^2 lambda from C(H)")
check(2*Nc == 6 and 4*gH == 12, "lambda Yukawa terms -6 y_t^4 and +12 lambda y_t^2")

def betas(t, Y, N):
    g3, g2, g1, yt, lam = Y
    n = N(math.exp(t))
    k16 = 1/(16*PI**2)
    B3, B2, B1 = (float(b3) + 8*n, float(b2) + 8*n, float(b1) + 40/3*n)
    gamH = 3*yt**2*(1 + n)
    dyt = yt*(1.5*yt**2 + gamH - 8*g3**2 - 2.25*g2**2 - 17/12*g1**2)
    dlam = (24*lam**2 + 4*lam*gamH - 6*yt**4*(1 + n) - lam*(9*g2**2 + 3*g1**2)
            + 0.375*(2*g2**4 + (g2**2 + g1**2)**2))
    return [k16*B3*g3**3, k16*B2*g2**3, k16*B1*g1**3, k16*dyt, k16*dlam]

MT = 172.57
Y0 = [1.1644, 0.6483, 0.3587, 0.9369, 0.1260]      # MSbar at m_t (two-loop matched, indicative)
def run(N, Qmax, Q0=MT, y0=Y0):
    stop = lambda t, Y, N: 4*PI - max(Y[0], Y[1], Y[2], Y[3], abs(Y[4]))
    stop.terminal = True
    neg = lambda t, Y, N: Y[4]
    sol = solve_ivp(betas, [math.log(Q0), math.log(Qmax)], y0, args=(N,), events=(stop, neg),
                    rtol=1e-9, atol=1e-12, max_step=0.05)
    return sol
sm = run(lambda Q: 0.0, 1.22e19)
yt_pl = sm.y[3, -1]
t_neg = sm.t_events[1]
check(sm.status == 0 and 0.3 < yt_pl < 0.5, f"truncated (SM) running: y_t stays perturbative to M_Pl, y_t = {yt_pl:.3f}")
print(f"     SM lambda turns negative at Q = {math.exp(t_neg[0]):.2e} GeV (one loop; the SM's metastability)")
check(len(t_neg) == 1 and 1e7 < math.exp(t_neg[0]) < 1e12, "SM lambda < 0 at 10^7-10^12 GeV (one loop crosses below the NNLO ~10^10)")

# ---------------------------------------------------------------------------------------
print("== 5. without the truncation: breakdown just above M")
def Nstep(l, Mv):
    L = l/Mv
    return lambda Q: C_LIN*(L/PI)*math.sqrt(Q*Q - Mv*Mv) if Q > Mv else 0.0   # exact large-Q weight
NAMES = ("g3", "g2", "g'", "y_t", "lambda")
def breakdown(l, Mv):
    """Q/M where the first coupling reaches 4 pi (and which), and Q/M where lambda first
    turns negative (only if lambda(M) > 0), starting from the SM couplings at M."""
    s0 = run(lambda Q: 0.0, Mv)
    y0 = list(s0.y[:, -1])
    s = run(Nstep(l, Mv), 1e6*Mv, Q0=Mv, y0=y0)
    te = s.t_events[0]
    assert len(te) == 1, "no breakdown found"
    Yb = s.y_events[0][0]
    who = NAMES[int(np.argmax([Yb[0], Yb[1], Yb[2], Yb[3], abs(Yb[4])]))]
    ln = s.t_events[1]
    ql = math.exp(ln[0])/Mv if (y0[4] > 0 and len(ln)) else None
    return math.exp(te[0])/Mv, who, ql, y0[4]
print("     LM      M (GeV)  Q_break/M   first   Q(lambda<0)/M   lambda(M)")
res = {}
for l in (1, 10, 100, 1e4):
    for Mv in (1e4, 1e17):
        qb, who, ql, l0 = breakdown(l, Mv)
        res[(l, Mv)] = (qb, who, ql)
        print(f"     {l:<7g} {Mv:<8.0e} {qb:<11.4g} {who:<7} {('-' if ql is None else f'{ql:.4g}'):<15} {l0:+.3f}")
check(all(v[0] < 200 for v in res.values()), "every axis (LM >= 1): a coupling reaches 4 pi within a factor 200 above M")
check(all(res[(l, Mv)][0] < res[(1, Mv)][0] for l in (10, 100, 1e4) for Mv in (1e4, 1e17)),
      "longer axis -> earlier breakdown (L-enhanced)")
check(res[(1e4, 1e17)][0] - 1 < 0.1 and res[(1e4, 1e4)][0] - 1 < 0.1,
      "long axis: breakdown within 10% of M, so on the half-line (L = oo) at M itself")
check(all(v[2] < v[0] for v in res.values() if v[2] is not None),
      "where lambda(M) > 0, lambda turns negative before the Landau pole (-6 y_t^4 per level)")

# ---------------------------------------------------------------------------------------
print("== 6. below M: the T parameter of the tower")
MZ, MW = 91.1876, 80.369
sw2 = 1 - (MW/MZ)**2; cw2 = 1 - sw2
def thp(y1, y2):
    if abs(y1 - y2) < 1e-9*max(y1, y2): return 0.0
    if y2 == 0: return y1
    return y1 + y2 - 2*y1*y2/(y1 - y2)*math.log(y1/y2)
def thm(y1, y2):
    if abs(y1 - y2) < 1e-9*max(y1, y2): return 0.0
    if y2 == 0: return 0.0
    return 2*math.sqrt(y1*y2)*((y1 + y2)/(y1 - y2)*math.log(y1/y2) - 2)
def Tparam(mu_u, VL, VR, mu_d):
    """Lavoura-Silva (1993) T for up states mu_u, down states mu_d, W couplings VL, VR (u x d)."""
    yu = [x**2/MZ**2 for x in mu_u]; yd = [x**2/MZ**2 for x in mu_d]
    UL, UR = VL @ VL.T, VR @ VR.T
    DL, DR = VL.T @ VL, VR.T @ VR
    s = 0.0
    for i in range(len(yu)):
        for j in range(len(yd)):
            s += (VL[i, j]**2 + VR[i, j]**2)*thp(yu[i], yd[j]) + 2*VL[i, j]*VR[i, j]*thm(yu[i], yd[j])
    for i in range(len(yu)):
        for j in range(i):
            s -= (UL[i, j]**2 + UR[i, j]**2)*thp(yu[i], yu[j]) + 2*UL[i, j]*UR[i, j]*thm(yu[i], yu[j])
    for i in range(len(yd)):
        for j in range(i):
            s -= (DL[i, j]**2 + DR[i, j]**2)*thp(yd[i], yd[j]) + 2*DL[i, j]*DR[i, j]*thm(yd[i], yd[j])
    return Nc*s/(16*PI*sw2*cw2)
T_top = Tparam([MT], np.array([[1.0]]), np.array([[0.0]]), [0.0])
check(abs(T_top/(Nc*MT**2/(16*PI*sw2*cw2*MZ**2)) - 1) < 1e-12, "check: SM top-bottom T = Nc m_t^2/(16 pi s^2 c^2 m_Z^2)")
# check 2: degenerate vector-like doublet, no mixing: T = 0
check(abs(Tparam([800.0], np.eye(1), np.eye(1), [800.0])) < 1e-12, "check: degenerate vector-like doublet gives T = 0")
# check 3: singlet top partner (mixing s_L, mass mT): Dawson-Furlan closed form
def T_singlet_LS(sL, mTp):
    cL = math.sqrt(1 - sL**2)
    VL = np.array([[cL], [sL]]); VR = np.zeros((2, 1))
    return Tparam([MT, mTp], VL, VR, [0.0])
sL, mTp = 0.15, 1500.0
r = mTp**2/MT**2
T_DF = T_top*sL**2*(-(1 + (1 - sL**2)) + sL**2*r + 2*(1 - sL**2)*r/(r - 1)*math.log(r))
check(abs((T_singlet_LS(sL, mTp) - T_top)/T_DF - 1) < 1e-9, "check: singlet top partner matches Dawson-Furlan")
def T_level(mv, yt=0.94):
    """One partner level: up block [[m, a],[0, m]] (D_u, S), down D_d at m; W: D_u-D_d, both hands."""
    A = yt*vev/math.sqrt(2)
    Uu, s, Vt = np.linalg.svd(np.array([[mv, A], [0, mv]]))
    # mass basis: L states = Uu^T (D_uL, S_L), R states = Vt (D_uR, S_R); doublet component = row 0
    VL = np.array([[Uu[0, i]] for i in range(2)])
    VR = np.array([[Vt[i, 0]] for i in range(2)])
    return Tparam(list(s), VL, VR, [mv])
Tl = [T_level(mv) for mv in (1e3, 2e3, 4e3)]
check(Tl[0] > 0 and abs(Tl[0]/Tl[1]/4 - 1) < 0.05 and abs(Tl[1]/Tl[2]/4 - 1) < 0.02,
      f"one level: T > 0, falls as 1/m^2 (T = {Tl[0]:.2e} at 1 TeV)")
kT = Tl[2]*(4e3)**2                                 # T_level ~ kT / m^2
def T_tower(Mv, l):
    L = l/Mv
    nmax = int(200*l) + 50
    return math.fsum(kT/(Mv**2 + (n*PI/L)**2) for n in range(1, nmax)) + kT*L/(PI*Mv)*(PI/2 - math.atan(nmax*PI/(L*Mv)))
Mv = 1e4
check(abs(T_tower(Mv, 1e3)/(kT*1e3/(2*Mv**2)) - 1) < 0.01, "tower: T = kT L/(2M) for long axes (L-enhanced, dim six)")
def M_T(l, Tmax=0.2):
    return brentq(lambda lgM: T_tower(10**lgM, l) - Tmax, 1.5, 25)
print("     indicative bound T_tower < 0.2 (valid for M >> y_t v / sqrt 2):")
MTb = {l: 10**M_T(l) for l in (10, 100, 1e4)}
for l, b in MTb.items():
    print(f"       LM = {l:<6g} M > {b:.3g} GeV")
check(min(MTb.values()) > 3*0.94*vev/math.sqrt(2), "the bounds lie above 3 y_t v / sqrt 2 (1/m^2 form valid)")
check(abs(math.log(MTb[1e4]/MTb[100])/math.log(10) - 1) < 0.02, "T bound grows as sqrt(LM)")
print(f"ALL {ok} CHECKS PASSED")
