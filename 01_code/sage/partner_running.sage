#!/usr/bin/env sage
# ---------------------------------------------------------------------------
# SOURCE: builds on heavy_massaxis_partners.sage (spectrum on the half-line y = x^4 >= 0:
#   one chiral zero mode exp(-M y), then a continuum m^2 = M^2 + k^2) and
#   gauge_fields_halfline.sage [D] (gauge fields independent of y, coupling to the
#   y-integrated current; [C]: a bulk gauge field on the flat semi-infinite half-line
#   is excluded because g_4^2 = g_5^2 / L -> 0).
# Standard one-loop QCD running: beta_0 = 11 - (2/3) n_f (SU(3), T_F = 1/2).
# Resolution adopted: ASSUMPTIONS.md Q20 (truncation ansatz); see u4_constraint_closure.sage.
# Supplementary Materials: step [P2], Sec. S5 (code index: Sec. S6).
# ---------------------------------------------------------------------------
#
# partner_running.sage                                [A] (assertion-hardened)
#
# QUESTION. DT's heavy mass-axis partners carry colour. Each quark field's partners
# form a CONTINUUM above M. What do they do to the running of the strong coupling?
#
#   [A] on an interval [0, L] (L -> oo is DT's half-line) the partner modes are
#       orthonormal, so a y-independent gluon couples to each one diagonally with
#       full strength: every partner is one complete colour-triplet Dirac flavour
#   [B] flavour count N(mu) ~ (L/pi) sqrt(mu^2 - M^2) per 5D quark field; with the
#       12 colour-triplet fields of three generations, asymptotic freedom (n_f < 16.5)
#       is lost at mu* with mu* -> M as L -> oo; Landau pole at M (1 + O((ML)^(-2/3)))
#   [C] vacuum polarisation of the partners is EXTENSIVE in L: the low-energy gluon
#       coupling is screened to zero as L -> oo (the same pathology that
#       gauge_fields_halfline [C] uses to exclude bulk gauge fields)
#   [D] DT's scales (M >~ 1 TeV, x^4 = gamma/a0 up to any physical density):
#       the effect sets in immediately above M
#   [E] escapes: DT's measure weight exp(-K_gamma gamma) makes the effect finite in L
#       but ~1/K with K = H0/c, still astronomically large; a compact mass axis shorter
#       than 1/Lambda works but contradicts the reading x^4 = gamma/a0
# ---------------------------------------------------------------------------

from sage.all import *

def check(cond, label):
    print("  [%s] %s" % ("PASS" if cond else "FAIL", label))
    assert cond, "ASSERTION FAILED: " + label

print("=" * 74)
print("partner_running.sage -- DT's partner continuum and the strong coupling")
print("=" * 74)

RR_ = RealField(80)

# ============================================================ [A]
print("\n[A] Partner modes on [0, L]: edge f_R(0) = 0, end f_R(L) = 0 (M = 1 units)")
# massive modes: f_R = sin(k y), m f_L = M sin(k y) - k cos(k y), k_n = n pi / L
def mode(n, L, M=1):
    k = n * pi / L; m = sqrt(M**2 + k**2)
    fR = lambda yy: sin(k * yy)
    fL = lambda yy: (M * sin(k * yy) - k * cos(k * yy)) / m
    nrm = numerical_integral(lambda yy: fL(yy)**2 + fR(yy)**2, 0, L)[0]
    return k, m, fL, fR, nrm
L0 = 20
G = matrix(RDF, 4, 4)
modes = [mode(n, L0) for n in range(1, 5)]
for a in range(4):
    for b in range(4):
        fLa, fRa, na = modes[a][2], modes[a][3], modes[a][4]
        fLb, fRb, nb = modes[b][2], modes[b][3], modes[b][4]
        G[a, b] = numerical_integral(lambda yy: fLa(yy) * fLb(yy) + fRa(yy) * fRb(yy), 0, L0)[0] / sqrt(na * nb)
check(max(abs(G[a, b] - (1 if a == b else 0)) for a in range(4) for b in range(4)) < 1e-8,
      "partner modes are orthonormal: the y-independent gluon couples diagonally, no mixing")
z0 = numerical_integral(lambda yy: exp(-2 * yy), 0, L0)[0]
ov = [numerical_integral(lambda yy: exp(-yy) * modes[a][2](yy), 0, L0)[0] for a in range(4)]
check(max(abs(o) for o in ov) < 1e-8 * sqrt(z0),
      "zero mode orthogonal to every partner (pair production only, as in heavy_massaxis_partners [B])")
print("    => each partner mode is one complete colour-triplet Dirac flavour of mass")
print("       m_n = sqrt(M^2 + (n pi / L)^2), with the full gauge coupling g.")

# ============================================================ [B]
print("\n[B] Flavour count and the one-loop beta function")
n_towers = 12          # 5D colour-triplet fields: (u_L, d_L) doublet, u^c, d^c, x 3 generations
n_light = 6            # SM quarks
def N_part(mu, L, M=1):          # partners below mu, per tower
    return 0 if mu <= M else floor(L / pi * sqrt(mu**2 - M**2))
def beta0(mu, L, M=1):
    return 11 - RR_(2) / 3 * (n_light + n_towers * N_part(mu, L, M))
def mu_star(L, M=1):             # smallest mu with beta0 < 0
    nneed = floor((16.5 - n_light) / n_towers) + 1      # partners per tower needed
    return sqrt(M**2 + (nneed * pi / L)**2)
for L in [1, 10, 100, 10**4]:
    print("    L = %-6s (units 1/M): asymptotic freedom lost at mu* = %.6f M" % (L, mu_star(L)))
check(mu_star(10**4) - 1 < 1e-6 and mu_star(1) > mu_star(10) > mu_star(100) > mu_star(10**4),
      "mu* decreases to M as L grows: on DT's half-line (L -> oo) asymptotic freedom is lost just above M")
# Landau pole: one-loop running from mu = M with alpha_s(M) = 0.088 (1 TeV)
def landau(L, a0=RR_(0.088), M=1):
    inv = 1 / a0; mu = RR_(M); dl = RR_(1e-4)
    while inv > 0 and mu < 1e6:
        inv += beta0(mu, L, M) / (2 * pi.n(80)) * dl
        mu *= exp(dl)
    return mu if inv <= 0 else oo
LP = {}
for L in [100, 1000, 10000]:
    LP[L] = landau(L)
    print("    L = %-6s alpha_s(M) = 0.088  ->  Landau pole at mu = %.5f M" % (L, LP[L]))
# for large L: beta_0 ~ -(16/pi) L sqrt(2 M x), x = mu - M, so x_pole ~ L^(-2/3)
r1 = (LP[100] - 1) / (LP[1000] - 1); r2 = (LP[1000] - 1) / (LP[10000] - 1)
print("    (mu_pole - M) ratios per factor 10 in L: %.2f, %.2f (L^(-2/3) predicts 4.64)" % (r1, r2))
check(LP[100] > LP[1000] > LP[10000] and 3.8 < r2 < 5.5,
      "the Landau pole approaches M as L grows, like M (1 + c (ML)^(-2/3))")

# ============================================================ [C]
print("\n[C] Screening: partner vacuum polarisation is extensive in L")
# 1/g^2 shift from fermions between m and Lambda: (T_F/(6 pi^2)) sum_n log(Lambda^2/m_n^2)
def shift(L, Lam, M=1):
    s = 0; n = 1
    while True:
        m = sqrt(M**2 + (n * pi / L)**2)
        if m >= Lam: break
        s += log(Lam**2 / m**2); n += 1
    return n_towers * RR_(1) / 2 / (6 * pi.n(80)**2) * s
Lam = 50
vals = [(L, shift(L, Lam)) for L in [10, 20, 40, 80]]
for L, v in vals:
    print("    L = %-3d  Delta(1/g^2) = %.4f   ratio to L = %.5f" % (L, v, v / L))
ratios = [v / L for L, v in vals]
check(abs(ratios[-1] / ratios[-2] - 1) < 0.02 and vals[-1][1] > 7 * vals[0][1],
      "Delta(1/g^2) grows linearly with L: as L -> oo the low-energy coupling g^2 -> 0")
print("    This is the pathology of gauge_fields_halfline [C] (g_4^2 = g_5^2/L -> 0),")
print("    now induced radiatively by the partner continuum even for a 4D gauge field.")

# ============================================================ [D]
print("\n[D] DT's scales")
hbarc = RR_(1.97327e-7); a0 = RR_(3.65e7)
M_eV = RR_(1.0e12); Minv = M_eV / hbarc                 # 1/m
for nm, rho in [("water", 1.0e3), ("nuclear", 2.3e17), ("Planck", 5.16e96)]:
    Lphys = RR_(rho) / a0                                # x^4 range up to that density
    LM = Lphys * Minv
    print("    mass axis up to %-8s density: L = %.2e m,  L*M = %.2e  ->  mu* - M ~ %.1e M"
          % (nm, Lphys, LM, (pi.n(80) / LM)**2 / 2))
check(RR_(1.0e3) / a0 * Minv > 1e13,
      "even cut at water density, L*M > 1e13: asymptotic freedom is lost within 1e-26 M of M")

# ============================================================ [E]
print("\n[E] Escapes")
print("    (i) DT's measure weight w(y) = exp(-K y), K = K_gamma a0 = H0/c, in the gauge")
print("        coupling: by completeness the summed polarisation ~ (1/pi) int w^2 dy = 1/(2 pi K)")
print("        per unit sqrt(mu^2 - M^2): finite in L but proportional to 1/K.")
H0, cc = RR_(2.27e-18), RR_(2.998e8)
K = H0 / cc
Neff_TeV = Minv / (2 * pi.n(80) * K)
print("        K = %.2e 1/m  ->  effective partner flavours per TeV ~ %.1e" % (K, Neff_TeV))
check(Neff_TeV > 1e40, "DT's own weight (K = H0/c) does not rescue asymptotic freedom")
print("    (ii) a compact mass axis with L < (pi/Lambda)(10.5/12): all partners above Lambda.")
print("         Consistent, but then x^4 = gamma/a0 cannot range over physical densities.")
print("    (iii) a cancellation of the bulk modes (as Pauli-Villars fields do for")
print("         lattice domain-wall fermions): not present in DT; would be new structure.")

print("""
NET.
  * Each of DT's coloured partner modes is a full-strength colour-triplet Dirac
    flavour (orthonormal modes, y-independent gluon). On DT's half-line their
    number below mu grows like (L/pi) sqrt(mu^2 - M^2) per quark field.
  * Consequences at one loop: asymptotic freedom is lost just above M, a Landau
    pole follows immediately, and the partners' vacuum polarisation, extensive in
    L, screens the low-energy gluon coupling to zero as L -> oo.
  * So DT's adopted 4D gluon (Q16) and its partner continuum (Q17) are not
    compatible as they stand. DT needs one of: a compact mass axis below 1/Lambda
    (abandoning x^4 = gamma/a0 over physical densities), a localising weight with
    a MICROSCOPIC scale (DT's own exp(-K_gamma gamma) is cosmological and fails),
    or a cancellation of the bulk modes (new structure).
  * ADOPTED (ASSUMPTIONS.md Q20): only the zero mode of each 5D field is
    dynamical. With no partners the colour sector is QCD with six flavours,
    asymptotically free at all scales.
  * Scope: one-loop, perturbative, interval regulator; the pure-gauge YM
    construction describes DT's colour sector only below M.
""")
print("ALL ASSERTIONS PASSED")
