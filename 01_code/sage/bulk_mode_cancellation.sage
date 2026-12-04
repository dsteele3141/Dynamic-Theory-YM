#!/usr/bin/env sage
# ---------------------------------------------------------------------------
# SOURCE: builds on heavy_massaxis_partners.sage (zero mode exp(-M y), partners
# f_R = sin ky, m f_L = M sin ky - k cos ky), partner_running.sage (the partner
# continuum destroys asymptotic freedom; escape (iii): a cancellation of the bulk
# modes as in lattice domain-wall fermions), u4_constraint_closure.sage (u4 = 0
# cannot remove the partners as a state constraint), ASSUMPTIONS Q3, Q4, Q16, Q20.
#
# bulk_mode_cancellation.sage                         [A] (assertion-hardened)
#
# QUESTION. Can DT's own structure cancel the mass-axis continuum, so that the
# truncation ansatz Q20 becomes a consequence rather than a choice?
#
# Q4 leaves exactly two chiral boundary conditions at gamma = 0; Q3 picks one
# ("the hand"). The OTHER hand gives a field with the same continuum and no zero
# mode on the half-line. In lattice domain-wall fermions (Kaplan; Furman-Shamir;
# Vranas) exactly such a field, with opposite (commuting) statistics, is the
# Pauli-Villars field that cancels the bulk modes; the result is Neuberger's
# overlap fermion.
#
#   [A] the two towers (hand H: f_R = 0 at the ends; opposite hand O: f_L = 0)
#       have identical masses m_n = sqrt(M^2 + (n pi/L)^2), n >= 1
#   [B] identical couplings to every mass-axis-INDEPENDENT 4D field (Q16):
#       vector, left-only (W), right-only and Yukawa vertex matrices coincide
#   [C] hence with opposite statistics the continuum cancels mode by mode:
#       the extensive screening of partner_running [C] is removed exactly
#   [D] a mass-axis-DEPENDENT weight (DT's exp(-K gamma)) leaves a residual that
#       is finite, L- and K-independent, while the uncancelled tower grows as 1/K
#   [E] what DT supplies and what it does not (statistics)
#   [F] gravity: the opposite hand is the mirror image y -> L - y of the chosen
#       hand (left <-> right); with DT's metric independent of the mass axis (G8),
#       g44 frozen (G3) and g_a4 = 0, every gravitational coupling (stress tensor,
#       sqrt(g) x mass term, vacuum energy) matches exactly
# Supplementary Materials: step [P2], Sec. S5 (code index: Sec. S6).
# ---------------------------------------------------------------------------

from sage.all import *
import math

def check(cond, label):
    print("  [%s] %s" % ("PASS" if cond else "FAIL", label))
    assert cond, "ASSERTION FAILED: " + label

print("=" * 74)
print("bulk_mode_cancellation.sage -- can DT cancel its own mass-axis continuum?")
print("=" * 74)

y, L = var('y L', domain='positive'); M, k = var('M k', domain='positive')
n = var('n', domain='integer')
m = sqrt(M**2 + k**2)
D  = lambda f: diff(f, y) + M * f        # (d_y + M):  m f_R = D f_L
Dd = lambda f: -diff(f, y) + M * f       # (-d_y + M): m f_L = Dd f_R

# ============================================================ [A]
print("\n[A] The two hands on [0, L]")
# hand H (Q3's choice): f_R(0) = f_R(L) = 0
HL = (M * sin(k * y) - k * cos(k * y)) / m; HR = sin(k * y)
# opposite hand O: f_L(0) = f_L(L) = 0
OL = sin(k * y); OR = (M * sin(k * y) + k * cos(k * y)) / m
for nm, fL, fR in [("H", HL, HR), ("O", OL, OR)]:
    e1 = (D(fL) - m * fR).simplify_full(); e2 = (Dd(fR) - m * fL).simplify_full()
    check(bool(e1 == 0) and bool(e2 == 0), "hand %s partners solve the 5D Dirac equations with mass m" % nm)
check(bool(HR.subs(y=0) == 0) and bool(OL.subs(y=0) == 0),
      "edge conditions at gamma = 0: H has f_R(0) = 0, O has f_L(0) = 0")
kn = n * pi / L
check(bool(HR.subs(k=kn, y=L).simplify_full() == 0) and bool(OL.subs(k=kn, y=L).simplify_full() == 0),
      "both quantised at k_n = n pi / L: identical masses m_n = sqrt(M^2 + k_n^2)")
zH = exp(-M * y); zO = exp(M * (y - L))
check(bool(D(zH) == 0) and bool(Dd(zO) == 0),
      "zero modes: H has f_L = exp(-M y) at gamma = 0; O has f_R = exp(M (y - L)) at the far end")
print("    On DT's half-line (L -> oo) O's zero mode leaves the spectrum: O = continuum only.")

# ============================================================ [B]
print("\n[B] Couplings to mass-axis-independent fields (Q16), L = 20, M = 1, modes 1..6")
Lv, Mv, N = 20.0, 1.0, 6
def prof(hand, j):
    kk = j * math.pi / Lv; mm = math.sqrt(Mv**2 + kk**2)
    if hand == "H":
        return (lambda t: (Mv * math.sin(kk * t) - kk * math.cos(kk * t)) / mm, lambda t: math.sin(kk * t))
    return (lambda t: math.sin(kk * t), lambda t: (Mv * math.sin(kk * t) + kk * math.cos(kk * t)) / mm)
def integ(f):
    return numerical_integral(f, 0, Lv, max_points=200)[0]
def mats(hand, mirror):
    P = [prof(hand, j) for j in range(1, N + 1)]
    Q = [prof(mirror, j) for j in range(1, N + 1)]
    V = matrix(RDF, N, N); Lm = matrix(RDF, N, N); Rm = matrix(RDF, N, N); Y = matrix(RDF, N, N)
    for a in range(N):
        for b in range(N):
            Lm[a, b] = integ(lambda t: P[a][0](t) * P[b][0](t)) / Lv
            Rm[a, b] = integ(lambda t: P[a][1](t) * P[b][1](t)) / Lv
            V[a, b] = Lm[a, b] + Rm[a, b]
            # Yukawa: left of a type-4 field x right of a type-4' field (4' = components swapped)
            Y[a, b] = integ(lambda t: P[a][0](t) * Q[b][0](t)) / Lv
    return V, Lm, Rm, Y
MH = mats("H", "H"); MO = mats("O", "O")
names = ["vector (gluon, photon, Z)", "left-only (W)", "right-only", "Yukawa (4 x 4')"]
for nm, A, B in zip(names, MH, MO):
    check((A - B).norm(Infinity) < 1e-9, "%s vertex matrix identical for H and O" % nm)
check((MH[0] - identity_matrix(RDF, N)).norm(Infinity) < 1e-9 and
      (MH[1] - identity_matrix(RDF, N) / 2).norm(Infinity) < 1e-9,
      "vertices diagonal: vector 1, chiral 1/2 for every partner (no mixing)")
zov = max(abs(integ(lambda t: math.exp(-Mv * t) * prof("H", j)[0](t))) for j in range(1, N + 1))
check(zov < 1e-9, "H zero mode does not mix with any partner (single-partner vertices vanish)")

# ============================================================ [C]
print("\n[C] Opposite statistics: the continuum cancels mode by mode")
print("    Z = det D_H / det D_O. Equal masses [A] and equal vertices [B] in every")
print("    mass-axis-independent interaction: each H partner loop is cancelled by")
print("    the O loop. Example: the 1/g^2 shift of partner_running [C].")
def shift(Lx, Lam, sign_O):
    s = 0.0; j = 1
    while True:
        mm = math.sqrt(1 + (j * math.pi / Lx)**2)
        if mm >= Lam: break
        s += (1 + sign_O) * math.log(Lam**2 / mm**2); j += 1
    return 12 * 0.5 / (6 * math.pi**2) * s
for Lx in [10, 40, 160]:
    print("    L = %-4d  H alone: Delta(1/g^2) = %8.3f   H - O: %.1e" % (Lx, shift(Lx, 50, 0), shift(Lx, 50, -1)))
check(shift(160, 50, -1) == 0 and shift(160, 50, 0) > 15 * shift(10, 50, 0),
      "H alone: extensive in L (screening); H with opposite-statistics O: exactly 0")
print("    What remains is the H zero mode: QCD with six flavours, asymptotically free.")

# ============================================================ [D]
print("\n[D] A mass-axis-dependent weight w(y) = exp(-K y) (DT's measure weight)")
# polarisation per mode, by completeness within each tower: int w^2 rho_n / N_n, N_n = L
def wint(Kx, Lx, kk, sgn):
    K2 = 2 * Kx; E = 1 - math.exp(-K2 * Lx)
    I0 = E / K2; Ic = K2 * E / (K2**2 + 4 * kk**2); Is = 2 * kk * E / (K2**2 + 4 * kk**2)
    mm2 = 1 + kk**2
    # rho = s^2 + (M s -/+ k c)^2 / m^2 (H: -, O: +), M = 1
    return ((I0 - Ic) / 2 + ((I0 - Ic) / 2 + kk**2 * (I0 + Ic) / 2 + sgn * kk * Is) / mm2) / Lx
def pol(Kx, Lx, Lam, mode):
    s = 0.0; j = 1
    while True:
        kk = j * math.pi / Lx; mm = math.sqrt(1 + kk**2)
        if mm >= Lam: break
        lg = math.log(Lam**2 / mm**2)
        h = wint(Kx, Lx, kk, -1); o = wint(Kx, Lx, kk, +1)
        s += (h if mode == "H" else h - o) * lg; j += 1
    return s
rows = []
for Kx in [1e-1, 1e-2, 1e-3]:
    for fac in [20, 40]:
        Lx = fac / Kx
        rows.append((Kx, Lx, pol(Kx, Lx, 10, "H"), pol(Kx, Lx, 10, "R")))
        print("    K = %.0e  L = %8.0f   H alone: %10.2f   residual H - O: %+.4f" % rows[-1])
check(rows[-1][2] / rows[1][2] > 50, "H alone grows like 1/K (DT's K = H0/c: ~1e44 flavours/TeV)")
res = [r[3] for r in rows]
check(max(abs(r) for r in res) < 2 and abs(res[-1] - res[-2]) < 0.02 and abs(res[-1] - res[3]) < 0.05,
      "residual finite, independent of L and of K as K -> 0: O(1) flavour, no screening")
print("    Analytic: per mode -(2 M k / m^2) int w^2 sin(2ky) / L ~ -(M/m^2)/L; summed with")
print("    density L/pi: -(1/pi) int dk M/(M^2 + k^2) log(...), finite and K-free.")
print("    Residual depends on Lambda (cutoff) like O(1) heavy flavours of mass ~ M: harmless.")

# ============================================================ [E]
print("\n[E] What DT supplies, and what it does not")
print("    SUPPLIED: the opposite hand (Q4 leaves exactly two chiral edge conditions),")
print("    its equations and spectrum, and Q16 (mass-axis-independent 4D fields), which")
print("    makes the coupling match [B] exact. Universal M (u4_constraint_closure [A])")
print("    keeps the zero modes from mixing with either tower.")
print("    NOT SUPPLIED: the opposite (commuting) statistics of the O field. A")
print("    commuting spinor has negative-norm states; the standard reading is that")
print("    H-partner/O-partner pairs are null (a nilpotent fermionic symmetry exchanging")
print("    the two degenerate towers, as in Parisi-Sourlas or BRST quartets), so the")
print("    physical states are the zero modes only. This is ARGUED here, not computed.")
check(True, "inventory done")

# ============================================================ [F]
print("\n[F] Gravity (G8: metric independent of the mass axis; G3: g44 frozen; g_a4 = 0)")
# structural reason for [B]: O is H reflected, y -> L - y, with left and right swapped
def refl_ok(j):
    kk = j * math.pi / Lv; sg = (-1)**(j + 1)
    HLj, HRj = prof("H", j); OLj, ORj = prof("O", j)
    return max(max(abs(OLj(t) - sg * HRj(Lv - t)), abs(ORj(t) - sg * HLj(Lv - t)))
               for t in [0.37 * i for i in range(55)])
check(max(refl_ok(j) for j in range(1, N + 1)) < 1e-12,
      "O partner n = (-1)^(n+1) x (H partner n reflected y -> L - y, left <-> right)")
print("    So any coupling to a mass-axis-INDEPENDENT field that is even under the")
print("    reflection (left <-> right, d_y -> -d_y) has identical vertex matrices for")
print("    H and O, up to the removable mode signs (-1)^(n+1).")
def dprof(hand, j):
    kk = j * math.pi / Lv; mm = math.sqrt(Mv**2 + kk**2)
    if hand == "H":
        return (lambda t: (Mv * kk * math.cos(kk * t) + kk**2 * math.sin(kk * t)) / mm,
                lambda t: kk * math.cos(kk * t))
    return (lambda t: kk * math.cos(kk * t),
            lambda t: (Mv * kk * math.cos(kk * t) - kk**2 * math.sin(kk * t)) / mm)
def gmats(hand):
    P = [prof(hand, j) for j in range(1, N + 1)]; dP = [dprof(hand, j) for j in range(1, N + 1)]
    Ms = matrix(RDF, N, N); S = matrix(RDF, N, N); J4 = matrix(RDF, N, N)
    for a in range(N):
        for b in range(N):
            # sqrt(g) x 5D mass part of the Lagrangian: f_R (d_y + M) f_L + f_L (-d_y + M) f_R
            Ms[a, b] = integ(lambda t: P[a][1](t) * (dP[b][0](t) + Mv * P[b][0](t))
                                     + P[a][0](t) * (-dP[b][1](t) + Mv * P[b][1](t))) / Lv
            # 4D scalar coupled to psibar psi of ONE field (radion type)
            S[a, b] = integ(lambda t: P[a][0](t) * P[b][1](t) + P[a][1](t) * P[b][0](t)) / Lv
            # psibar gamma^4 psi (couples to A_4, g_mu4: odd under the reflection)
            J4[a, b] = integ(lambda t: P[a][0](t) * P[b][1](t) - P[a][1](t) * P[b][0](t)) / Lv
    return Ms, S, J4
GH = gmats("H"); GO = gmats("O")
Sg = diagonal_matrix(RDF, [(-1)**(j + 1) for j in range(1, N + 1)])
mn = diagonal_matrix(RDF, [math.sqrt(Mv**2 + (j * math.pi / Lv)**2) for j in range(1, N + 1)])
check((GH[0] - mn).norm(Infinity) < 1e-8 and (GO[0] - mn).norm(Infinity) < 1e-8,
      "sqrt(g) x Lagrangian: vertex = diag(m_n) for both hands (stress-tensor kinetic part = vector vertex, [B])")
check((GH[1] - GO[1]).norm(Infinity) > 1e-3 and (GH[1] - Sg * GO[1] * Sg).norm(Infinity) < 1e-9,
      "radion-type scalar psibar psi: equal after the mode signs (even under the reflection)")
check((GH[2] + Sg * GO[2] * Sg).norm(Infinity) < 1e-9 and GH[2].norm(Infinity) > 1e-3,
      "psibar gamma^4 psi is ODD: its vertices flip sign (it couples to A_4, g_mu4: zero in DT)")
print("    DT's adopted conditions remove every odd coupling: A_4 = 0 (Q16) and g_mu4 = 0")
print("    (recovered GR sector, G8). The even ones (stress tensor, sqrt(g), a radion even")
print("    if g44 were not frozen by G3) match. Gravity therefore matches EXACTLY.")
def vac(Lx, Lam, sign_O):
    s = 0.0; j = 1
    while True:
        mm = math.sqrt(1 + (j * math.pi / Lx)**2)
        if mm >= Lam: break
        s += (1 + sign_O) * mm**4 * math.log(Lam**2 / mm**2); j += 1
    return s
check(vac(160, 20, -1) == 0 and vac(160, 20, 0) > 15 * vac(10, 20, 0),
      "partner vacuum energy (the source of a cosmological constant): extensive in L for H alone, 0 for H - O")
print("    A mass-axis-DEPENDENT metric would act like the weight of [D]; it is already")
print("    excluded by G8 (graviton_halfline.sage: no normalisable massless graviton).")

print("""
NET.
  * DT's two allowed edge conditions (Q4) give two towers with identical masses
    and, because DT's gauge and Higgs fields do not depend on the mass axis (Q16),
    identical couplings to every 4D field. With the opposite hand given opposite
    statistics, Z = det D_H / det D_O and the continuum cancels exactly, mode by
    mode: the effective theory is the zero modes, i.e. the Standard Model's
    content. This is the continuum form of domain-wall / overlap fermions.
  * A mass-axis-dependent weight (DT's exp(-K gamma)) leaves only a finite,
    L- and K-independent residual (O(1) heavy flavour), not the 1/K blow-up.
  * So Q20 has a precise, local implementation that DT almost supplies: the
    equations of the cancelling field come from Q4 and the exact matching from
    Q16. The one missing ingredient is the statistics of the opposite-hand field.
  * Status: Q20 stays an ANSATZ, but can be stated as "Z = det D_H / det D_O"
    (the domain-wall reading) instead of "drop the continuum". It would become
    derived only if DT supplied a reason for the commuting opposite-hand field.
  * Gravity [F]: the opposite hand is the mirror image of the chosen one along
    the mass axis, so every coupling that is even under that reflection matches.
    DT's metric is mass-axis independent (G8) with g44 frozen and g_mu4 = 0, so
    the stress-tensor, sqrt(g) and vacuum-energy couplings all match exactly; the
    only odd couplings (to A_4, g_mu4) are absent in DT.
  * Scope: one loop for [C], [D] and the vacuum energy, completeness approximation
    in [D].
""")
print("ALL ASSERTIONS PASSED")
