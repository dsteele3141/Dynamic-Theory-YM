# Lower bound on the partner mass M from the measured running of alpha_s at the TeV scale.
# Assertion-hardened (stops at the first failed check). Python 3 + numpy + scipy.
#
# Model (paper sec:partners, eq:5drun; SM S4). Untruncated DT: each of the 12 colour-triplet
# 5D fields of three generations carries a tower of Dirac partners with masses
# m_n^2 = M^2 + (n pi/L)^2, n >= 1 (interval [0, L], Dirichlet on f_R). At one loop the tower
# shifts 1/g^2 between M_Z and Q by
#     d(1/g^2) = -12 sum_n [D(Q^2, m_n^2) - D(M_Z^2, m_n^2)],
# D = standard 4D vacuum polarisation per Dirac fundamental flavour. Continuum limit:
# -12 (L/pi)[S(Q) - S(M_Z)] + endpoint term (checked against partner_5d_running.py).
# Parameters: M and the dimensionless length l = L M (number of partner levels per unit M of
# fifth momentum is l/pi). DT's half-line is l -> infinity.
#
# Data: ATLAS TEEC, 13 TeV, alpha_s(Q) at 10 scales Q = 651..2094 GeV (JHEP 07 (2023) 085,
# arXiv:2301.09351, HEPData ins2625697 table "Strong Coupling at scale Q TEEC (MMHT 2014)",
# doi 10.17182/hepdata.135073.v2/t51). ATEEC table used as a cross-check.
# Anchor: alpha_s(M_Z) = 0.1180 +- 0.0009 (PDG 2024 world average), a Gaussian prior on the
# one free nuisance of the SM curve.
#
# Statistics: chi^2(M, l) profiled over alpha_s(M_Z); covariance = experimental errors
# uncorrelated + scale, PDF, non-pQCD and modelling each fully correlated across Q
# (asymmetric errors symmetrised to the larger side: conservative). 95% CL exclusion where
# chi^2 - chi^2_SM > 3.84 (SM = partners decoupled, M -> infinity, nested).
#
# Approximations, stated in the paper: (i) the ATLAS points were extracted assuming SM
# running, incl. SM PDF evolution; refitting with modified DGLAP is not attempted.
# (ii) The partner term is one-loop and added to the SM curve; for Q >> M it is the linear
# (non-analytic, robust) running; for Q << M it is the L-enhanced dimension-6 term, which a
# tuned bulk counterterm could shift. Each bound is labelled by the regime that sets it.
import csv, math, os
import numpy as np
from scipy.integrate import quad, solve_ivp
from scipy.optimize import minimize_scalar, brentq

PI = math.pi
HERE = os.path.dirname(os.path.abspath(__file__))
MZ, MT = 91.1876, 172.57
AS_MZ, AS_MZ_ERR = 0.1180, 0.0009
NF5 = 12
ok = 0

def check(cond, msg):
    global ok
    assert cond, "FAILED: " + msg
    ok += 1
    print("  ok:", msg)

# ---------------------------------------------------------------- data
def load(name):
    rows = []
    with open(os.path.join(HERE, "data", name), newline="") as f:
        for r in csv.reader(l for l in f if not l.startswith("#")):
            if not r or not r[0][0].isdigit():
                continue
            v = [float(x) for x in r]
            Q, a = v[0], v[1]
            exp = max(abs(v[2]), abs(v[3]))
            corr = [max(abs(v[i]), abs(v[i+1])) for i in (4, 6, 8, 10)]
            rows.append((Q, a, exp, corr))
    Q = np.array([r[0] for r in rows]); a = np.array([r[1] for r in rows])
    cov = np.diag([r[2]**2 for r in rows])
    for k in range(4):
        s = np.array([r[3][k] for r in rows]); cov += np.outer(s, s)
    return Q, a, cov

print("== 1. data")
Qd, ad, cov = load("atlas2023teec_alphas_Q_TEEC_MMHT2014.csv")
Qa, aa, cova = load("atlas2023teec_alphas_Q_ATEEC_MMHT2014.csv")
check(len(Qd) == 10 and abs(Qd[0] - 650.85) < 1e-9 and abs(Qd[-1] - 2094.3) < 1e-9,
      "ATLAS TEEC: 10 points, Q = 650.85 ... 2094.3 GeV")
check(np.all(np.linalg.eigvalsh(cov) > 0), "covariance positive definite")
icov, icova = np.linalg.inv(cov), np.linalg.inv(cova)

# ---------------------------------------------------------------- SM running
def beta(t, y, nf):
    a = y[0]/(4*PI)
    b0 = 11 - 2*nf/3; b1 = 102 - 38*nf/3
    return [-2*(4*PI)*(b0*a**2 + b1*a**3)]   # d alpha / d ln Q, two loops

def alpha_sm(Q, as_mz):
    """Two-loop SM alpha_s(Q), nf = 5 below m_t, 6 above (continuous matching at this order)."""
    Q = np.atleast_1d(Q).astype(float); out = np.empty_like(Q)
    at = solve_ivp(beta, [0, math.log(MT/MZ)], [as_mz], args=(5,), rtol=1e-11, atol=1e-14).y[0, -1]
    for i, q in enumerate(Q):
        if q <= MT:
            out[i] = solve_ivp(beta, [0, math.log(q/MZ)], [as_mz], args=(5,), rtol=1e-11, atol=1e-14).y[0, -1]
        else:
            out[i] = solve_ivp(beta, [0, math.log(q/MT)], [at], args=(6,), rtol=1e-11, atol=1e-14).y[0, -1]
    return out

print("== 2. SM running")
a1 = alpha_sm(1000.0, 0.118)[0]
print(f"    alpha_s(1 TeV) = {a1:.5f} from alpha_s(M_Z) = 0.118 (two loops)")
check(0.0880 < a1 < 0.0890, "two-loop alpha_s(1 TeV) within 0.0880-0.0890 (three-loop value 0.0885)")
# one-loop slope check: d(1/alpha)/d lnQ = b0/(2pi), b0 = 7 above m_t
eps = 1e-3
s = (1/alpha_sm(2000*math.exp(eps), 0.118)[0] - 1/alpha_sm(2000, 0.118)[0])/eps
check(abs(s - 7/(2*PI))/(7/(2*PI)) < 0.05, "d(1/alpha)/d lnQ = 7/(2 pi) above m_t, up to two-loop terms")

# ---------------------------------------------------------------- partner term
def D(Q2, m2):
    return quad(lambda x: x*(1-x)*math.log1p(x*(1-x)*Q2/m2), 0, 1, epsabs=0, epsrel=1e-12)[0]/(4*PI**2)

def S(Q, M):
    f = lambda x: x*(1-x)*(x*(1-x)*Q*Q)/(math.sqrt(M*M + x*(1-x)*Q*Q) + M)
    return quad(f, 0, 1, epsabs=0, epsrel=1e-12)[0]/(4*PI)

def tower(Q, M, l, nmax_cont=4000):
    """sum_n [D(Q^2,m_n^2) - D(MZ^2,m_n^2)], m_n^2 = M^2 + (n pi M/l)^2; explicit + continuum tail."""
    k = PI*M/l
    N = min(nmax_cont, int(60*Q/k) + 1)
    tot = math.fsum(D(Q*Q, M*M + (n*k)**2) - D(MZ*MZ, M*M + (n*k)**2) for n in range(1, N+1))
    a = (N + 0.5)*k
    tail = quad(lambda kk: D(Q*Q, M*M + kk*kk) - D(MZ*MZ, M*M + kk*kk), a, math.inf,
                epsabs=0, epsrel=1e-9, limit=200)[0]/k
    return tot + tail

def dinv_alpha(Q, M, l):
    """Partner shift of 1/alpha_s between M_Z and Q: 4 pi d(1/g^2)."""
    if l == math.inf:
        raise ValueError
    if l > 200:     # continuum: (L/pi)[S(Q)-S(MZ)] - [D(Q)-D(MZ)]/2 at k = 0
        t = l/(PI*M)*(S(Q, M) - S(MZ, M)) - (D(Q*Q, M*M) - D(MZ*MZ, M*M))/2
    else:
        t = tower(Q, M, l)
    return -4*PI*NF5*t

print("== 3. partner term")
for (Q, M, l) in ((1500.0, 500.0, 50.0), (800.0, 2000.0, 100.0)):
    disc = tower(Q, M, l)
    cont = l/(PI*M)*(S(Q, M) - S(MZ, M)) - (D(Q*Q, M*M) - D(MZ*MZ, M*M))/2
    check(abs(disc/cont - 1) < 1e-4, f"tower = continuum + endpoint term, Q={Q:.0f}, M={M:.0f}, l={l:.0f}")
Q, M = 2.0e4, 100.0
lin = (S(2*Q, M) - S(Q, M))/Q
check(abs(lin/(3/512) - 1) < 0.02, "Q >> M: S grows linearly, slope 3/512 (eq:5drun)")
print(f"    so above M: d(1/alpha) ~ -(9/32) l Q/M, i.e. -0.28 per unit Q/M per unit l")

# ---------------------------------------------------------------- fit
def chi2_curve(pred, a, ic):
    r = a - pred
    return float(r @ ic @ r)

def chi2(M, l, Q=Qd, a=ad, ic=icov):
    shift = 0.0 if M is None else np.array([dinv_alpha(q, M, l) for q in Q])
    def f(as_mz):
        inv = 1/alpha_sm(Q, as_mz) + shift
        if np.any(inv <= 0):
            return 1e9
        return chi2_curve(1/inv, a, ic) + ((as_mz - AS_MZ)/AS_MZ_ERR)**2
    r = minimize_scalar(f, bounds=(AS_MZ - 6*AS_MZ_ERR, AS_MZ + 6*AS_MZ_ERR), method="bounded",
                        options={"xatol": 1e-8})
    return r.fun, r.x

print("== 4. Standard Model fit")
c_sm, as_fit = chi2(None, None)
print(f"    SM: chi2 = {c_sm:.2f} for 10 points + prior, alpha_s(M_Z) = {as_fit:.4f}")
check(c_sm < 23.2, "SM describes the TEEC running (chi2 < 23.2, p > 1% for 10 dof)")
check(abs(as_fit - AS_MZ) < 2*AS_MZ_ERR, "fitted alpha_s(M_Z) within 2 sigma of the world average")

def M_bound(l, Q=Qd, a=ad, ic=icov, c0=None):
    """Smallest M allowed at 95% CL (Delta chi2 = 3.84) for fixed l."""
    c0 = chi2(None, None, Q, a, ic)[0] if c0 is None else c0
    g = lambda lgM: chi2(10**lgM, l, Q, a, ic)[0] - c0 - 3.84
    lo, hi = 1.0, 9.0
    check(g(lo) > 0, f"l = {l:g}: M = 10 GeV excluded")
    while g(hi) > 0:
        hi += 3
    return 10**brentq(g, lo, hi, xtol=1e-4)

print("== 5. sensitivity: injected partner signal is found")
Minj, linj = 800.0, 10.0
shift = np.array([dinv_alpha(q, Minj, linj) for q in Qd])
a_inj = 1/(1/alpha_sm(Qd, AS_MZ) + shift)
c_sm_inj = chi2(None, None, Qd, a_inj)[0]
c_true = chi2(Minj, linj, Qd, a_inj)[0]
print(f"    pseudo-data with M = 800 GeV, l = 10: chi2(SM) = {c_sm_inj:.1f}, chi2(true) = {c_true:.2g}")
check(c_true < 1e-3, "the true (M, l) fits the injected pseudo-data exactly")
check(c_sm_inj > 3.84, "the SM is rejected on the injected pseudo-data")
scan = {M: chi2(M, linj, Qd, a_inj)[0] for M in (400.0, 600.0, 800.0, 1100.0, 1600.0)}
check(min(scan, key=scan.get) == 800.0, "a scan in M recovers the injected M = 800 GeV")

print("== 6. 95% CL lower bounds on M (ATLAS TEEC)")
results = []
for l in (1.0, 3.0, 10.0, 30.0, 100.0, 1e3, 1e4, 1e6):
    Mb = M_bound(l, c0=c_sm)
    reg = "linear (robust)" if Mb < Qd[-1] else "dimension-6 (counterterm-sensitive)"
    results.append((l, Mb, reg))
    print(f"    l = L M = {l:>8g}: M > {Mb:8.4g} GeV   [{reg}]")
Ms = [r[1] for r in results]
check(all(x < y for x, y in zip(Ms, Ms[1:])), "the bound on M grows with the length l")
check(results[0][1] < Qd[-1], "for l = 1 the bound lies inside the data range (linear regime)")
r_hi = results[-1][1]/results[-2][1]
check(abs(r_hi/math.sqrt(1e6/1e4) - 1) < 0.15,
      "for large l the bound scales as sqrt(l) (dimension-6 term l Q^2/M^2)")
l_star = brentq(lambda lg: M_bound(10**lg, c0=c_sm) - Qd[-1], 0.0, 4.0, xtol=1e-3)
print(f"    the bound reaches the top data point Q = {Qd[-1]:.0f} GeV at l = {10**l_star:.3g}")

print("== 7. DT's lengths: l = L M with L at physical densities")
HBARC = 1.973269804e-16
a0 = 3.65e7
for name, rho in (("water", 1000.0), ("nuclear", 2.3e17)):
    L = rho/a0/HBARC                                 # GeV^-1
    # bound in the dimension-6 regime: M^2 > const * l = const * L M  ->  M > const * L
    l1 = 1e6
    c = results[-1][1]**2/l1                         # M^2 = c l
    Mmin = c*L
    print(f"    {name}: L = {L:.3g} /GeV -> M > {Mmin:.2g} GeV (dimension-6 regime)")
    check(Mmin > 1e9, f"{name}: data push M far above the TeV scale (> 1e9 GeV)")

print("== 8. cross-check with the ATEEC extraction")
for l in (1.0, 100.0):
    Mt = [r[1] for r in results if r[0] == l][0]
    Ma = M_bound(l, Qa, aa, icova)
    print(f"    l = {l:g}: TEEC M > {Mt:.4g} GeV, ATEEC M > {Ma:.4g} GeV")
    check(0.4 < Ma/Mt < 2.5, f"l = {l:g}: TEEC and ATEEC bounds agree within a factor 2.5")

print(f"ALL {ok} CHECKS PASSED")
