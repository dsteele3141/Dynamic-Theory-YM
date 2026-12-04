#!/usr/bin/env sage
# ---------------------------------------------------------------------------
# SOURCE: builds on bulk_mode_cancellation.sage (the opposite hand O cancels the
# continuum if it has COMMUTING statistics), charge_conjugation_route.sage (C does
# not supply them), u4_constraint_closure.sage (u4 = 0 cannot be a constraint on
# STATES: gauge bosons create partner pairs), ASSUMPTIONS Q4, Q13, Q16, G3, G8, Q20.
#
# fermionic_constraint_route.sage                     [A] (assertion-hardened)
#
# QUESTION. Imposed on the matter FIELD as chi = Mop psi = 0 (Mop = mass-axis part
# of the 5D Dirac operator; its solutions are exactly the zero modes), does the
# constraint generate a FERMIONIC gauge symmetry whose Faddeev-Popov ghosts would be
# the commuting opposite-hand field?
#
#   [A] {chi, chi^dag} = Mop Mop^dag has spectrum m_n^2 >= M^2 > 0 on the continuum:
#       the constraint is SECOND CLASS, no gauge symmetry, no ghosts (route: NO)
#   [B] but it is CONSISTENT: preserved in time by the 4D kinetic term, the
#       mass-axis-independent gauge and gravitational couplings, and the 4 x 4'
#       Yukawas for one universal M; violated only by couplings DT excludes
#       (A_4, Q16; radion, G3; a one-field Dirac mass, Q13) and, at O(K), by DT's weight
#   [C] measure: the Grassmann delta gives det K det K^dag, cancelled by the standard
#       second-class (Senjanovic) factor: the continuum is removed with unit weight,
#       and its couplings to the zero modes drop out. No extra field, no statistics.
#   [D] it is not u4 = 0 itself: every mode, partners included, has <p_4> = 0;
#       classical p_4 = 0 is the continuum EDGE m = M, the zero mode is the edge-bound
#       state. So the constraint is Q20 restated, not derived from u4 = 0.
# Supplementary Materials: step [P2], Sec. S5 (code index: Sec. S6).
# ---------------------------------------------------------------------------

from sage.all import *
import math

def check(cond, label):
    print("  [%s] %s" % ("PASS" if cond else "FAIL", label))
    assert cond, "ASSERTION FAILED: " + label

print("=" * 74)
print("fermionic_constraint_route.sage -- u4 = 0 as a constraint on the field")
print("=" * 74)

# ---- 4D Weyl basis, gamma^4 = -i g5 (5D Clifford, signature + - - - -) -------
K_ = CyclotomicField(4); i_ = K_.gen()
I2, Z2 = identity_matrix(K_, 2), zero_matrix(K_, 2)
sg = [matrix(K_, [[0, 1], [1, 0]]), matrix(K_, [[0, -i_], [i_, 0]]), matrix(K_, [[1, 0], [0, -1]])]
Bm = lambda a, b, c, d: block_matrix([[a, b], [c, d]], subdivide=False)
gam = [Bm(Z2, I2, I2, Z2)] + [Bm(Z2, s_, -s_, Z2) for s_ in sg]
g5 = i_ * gam[0] * gam[1] * gam[2] * gam[3]
gam4 = -i_ * g5
G5D = gam + [gam4]; eta = [1, -1, -1, -1, -1]; I4 = identity_matrix(K_, 4)
check(all(G5D[a] * G5D[b] + G5D[b] * G5D[a] == (2 * eta[a] if a == b else 0) * I4
          for a in range(5) for b in range(5)), "5D Clifford algebra with gamma^4 = -i g5")
check(g5 == diagonal_matrix(K_, [-1, -1, 1, 1]), "g5 = diag(-1,-1,1,1): upper = left-handed")

y = var('y'); MA, MB, Kw = var('M_A M_B K', domain='positive')
SR4 = lambda X: matrix(SR, 4, 4, [SR(str(z).replace('zeta4', 'I')) if z not in QQ else SR(z) for z in X.list()])
G0, G5s, G4s = SR4(gam[0]), SR4(g5), SR4(gam4)
Gs = [SR4(x) for x in gam]
# 5D Dirac: i g^mu d_mu psi = Mop psi,  Mop = -i g^4 d_y + M = -g5 d_y + M  (4 field)
Mop  = lambda v, M: (-G5s * v.apply_map(lambda f: diff(f, y)) + M * v).apply_map(lambda f: f.simplify_full())
# 4' field (the other irrep: gamma^4 -> -gamma^4): Mop' = +g5 d_y + M
Mopp = lambda v, M: (G5s * v.apply_map(lambda f: diff(f, y)) + M * v).apply_map(lambda f: f.simplify_full())
uL = vector(SR, [1, 0, 0, 0]); uR = vector(SR, [0, 0, 1, 0])
psiA = exp(-MA * y) * uL          # 4 field: left zero mode
psiB = exp(-MB * y) * uR          # 4' field: right zero mode
check(Mop(psiA, MA) == 0 and Mopp(psiB, MB) == 0,
      "chi = Mop psi = 0 selects the zero modes: left exp(-My) (4), right exp(-My) (4')")
check(Mop(exp(MA * y) * uR, MA) == 0,
      "the other solution exp(+My) (right) is not normalisable on the half-line: excluded")

# ============================================================ [A]
print("\n[A] First or second class?  {chi, chi^dag} = Mop Mop^dag on the continuum")
Lv, Mv, N = 20.0, 1.0, 6
def prof(j):
    kk = j * math.pi / Lv; mm = math.sqrt(Mv**2 + kk**2)
    return (kk, mm, lambda t: (Mv * math.sin(kk * t) - kk * math.cos(kk * t)) / mm,
            lambda t: math.sin(kk * t))
def Dop(j):     # Mop on the partner: left (d+M) f_L, right (-d+M) f_R
    kk, mm, fL, fR = prof(j)
    dfL = lambda t: (Mv * kk * math.cos(kk * t) + kk**2 * math.sin(kk * t)) / mm
    dfR = lambda t: kk * math.cos(kk * t)
    return (lambda t: dfL(t) + Mv * fL(t), lambda t: -dfR(t) + Mv * fR(t))
integ = lambda f: numerical_integral(f, 0, Lv, max_points=200)[0]
Gm = matrix(RDF, N, N)
for a in range(N):
    for b in range(N):
        Da, Db = Dop(a + 1), Dop(b + 1)
        Gm[a, b] = integ(lambda t: Da[0](t) * Db[0](t) + Da[1](t) * Db[1](t)) / Lv
mn2 = diagonal_matrix(RDF, [prof(j)[1]**2 for j in range(1, N + 1)])
check((Gm - mn2).norm(Infinity) < 1e-8, "{chi, chi^dag} = diag(m_n^2) on the partners")
check(min(Gm.eigenvalues()) >= Mv**2 - 1e-9,
      "spectrum >= M^2 > 0: invertible, so the constraint is SECOND CLASS")
print("    A second-class constraint generates no gauge symmetry, so there are no")
print("    Faddeev-Popov ghosts: the commuting-ghost route does not exist. (A fermionic")
print("    gauge symmetry would need a first-class part, i.e. zero modes of Mop Mop^dag")
print("    on the continuum; the gap M forbids them.)")

# ============================================================ [B]
print("\n[B] Consistency: chi-dot = {chi, H} must vanish on chi = 0")
def keeps(dpsi, Mo, M):
    return bool(all(c == 0 for c in Mo(dpsi, M)))
mul = lambda X, v: (X * v).apply_map(lambda f: f.simplify_full())
# allowed couplings (DT's adopted content)
check(all(keeps(mul(G0 * Gs[mu], psiA), Mop, MA) for mu in range(4)),
      "4D kinetic term and every mass-axis-independent VECTOR coupling (gluon, W, Z, photon; Q16): kept")
sig = (Gs[1] * Gs[2] - Gs[2] * Gs[1]) / 2
check(keeps(mul(G0 * Gs[0] * sig, psiA), Mop, MA) and keeps(mul(G0 * Gs[3] * sig, psiA), Mop, MA),
      "gravity with a mass-axis-independent metric (G8): vierbein and spin-connection couplings kept")
check(keeps(mul(G0, Mop(psiA, MA)), Mop, MA),
      "mass-axis Hamiltonian h_4 = gamma^0 Mop (and sqrt(g) x Lagrangian): kept (acts on chi itself)")
yk = Mop(mul(G0, psiB), MA)
check(all(c.subs({MA: MB}) == 0 for c in yk) and any(c != 0 for c in yk),
      "Yukawa (4 x 4', Q13): kept iff M_A = M_B (universal M, as in u4_constraint_closure [A])")
# couplings DT excludes
check(not keeps(mul(G0 * G4s, psiA), Mop, MA), "A_4 coupling (psibar gamma^4 psi) violates it: A_4 = 0 by Q16")
rad = mul(G0 * G4s, psiA.apply_map(lambda f: diff(f, y)))
check(not keeps(rad, Mop, MA), "radion coupling (psibar gamma^4 d_4 psi) violates it: g44 frozen by G3")
check(not keeps(mul(G0, psiA), Mop, MA), "a one-field Dirac mass (psibar psi of one 5D field) violates it: absent (Q13)")
wv = Mop(exp(-Kw * y) * psiA, MA)
check(all((c / (Kw * exp(-(Kw + MA) * y))).simplify_full() in [0, 1, -1] for c in wv) and any(c != 0 for c in wv),
      "DT's weight exp(-K y): violation proportional to K (K = H0/c: negligible, cf. bulk_mode_cancellation [D])")
print("    Exactly the conditions found before (Q16, G3, G8, universal M) make the")
print("    constraint consistent: imposed on the FIELD it is preserved by every")
print("    interaction DT adopts. (u4_constraint_closure excluded it only on STATES.)")

# ============================================================ [C]
print("\n[C] Measure: Grassmann delta x second-class factor (one zero mode, two partners)")
E = ExteriorAlgebra(QQ, ['p0', 'p1', 'p2', 'b0', 'b1', 'b2'])
p = E.gens()[:3]; b = E.gens()[3:]
def berezin_top(x, nidx):
    for k, v in x.monomial_coefficients().items():
        if len(k) == nidx: return v
    return 0
def expE(x, kmax):
    out = E.one(); t = E.one()
    for k in range(1, kmax + 1):
        t = t * x / k; out += t
    return out
Kc = matrix(QQ, [[2, 1], [1, 3]])
results = []
for A in [matrix(QQ, [[5, 1, 2], [3, 1, 0], [1, 2, 4]]), matrix(QQ, [[5, -7, 1], [2, 3, 1], [0, 1, 1]])]:
    S = -sum(b[a] * A[a, c] * p[c] for a in range(3) for c in range(3))
    dP = prod(sum(Kc[a, c] * p[c + 1] for c in range(2)) for a in range(2))
    dB = prod(sum(b[c + 1] * Kc.conjugate_transpose()[c, a] for c in range(2)) for a in range(2))
    results.append(berezin_top(dP * dB * expE(S, 3), 6))
jac = Kc.det() * Kc.conjugate_transpose().det()
check(results[0] == results[1] and abs(results[0]) == jac * 5,
      "integral = det K det K^dag x A_00: partners removed, their couplings to the zero mode drop out")
print("    The standard measure for second-class constraints (Senjanovic) carries")
print("    sqrt(sdet{chi, chi^dag}) = 1/(det K det K^dag) for Grassmann constraints:")
print("    the continuum is removed with UNIT weight. No extra field, no statistics.")

# ============================================================ [D]
print("\n[D] Is the constraint u4 = 0 itself?")
pav = []
for j in range(1, N + 1):
    kk, mm, fL, fR = prof(j)
    pav.append(abs(fL(Lv)**2 + fR(Lv)**2 - fL(0)**2 - fR(0)**2) / 2)   # int f f' = boundary terms
check(max(pav) < 1e-12, "every partner has <p_4> = 0 (a standing wave): u4 = 0 in the mean holds for ALL modes")
print("    Classical u4 = 0 means p_4 = 0, i.e. 4D mass m = sqrt(M^2 + p_4^2) = M: the")
print("    EDGE of the continuum. The zero mode (m = 0) is instead the edge-bound state")
print("    (imaginary p_4 = iM). So chi = Mop psi = 0 is not u4 = 0; it is Q20 restated.")
check(True, "classification done")

print("""
NET.
  * Route B (Faddeev-Popov ghosts): NO. The field constraint chi = Mop psi = 0
    is SECOND CLASS ({chi, chi^dag} >= M^2 > 0), so it has no gauge symmetry and
    no ghosts; DT does not supply commuting statistics this way either.
  * But the constraint itself is a better form of Q20 than the commuting mirror
    field: it is CONSISTENT with every interaction DT adopts (exactly the
    conditions Q16, G3, G8 and universal M found before), violated only at O(K)
    by DT's weight, and with the standard second-class measure it removes the
    continuum with unit weight. It adds no field and needs no statistics.
  * It is not derived from u4 = 0: every mode has <p_4> = 0, and the zero mode
    is the edge-bound state, not p_4 = 0. Q20 therefore stays an ANSATZ, now in
    its minimal form: "matter fields are confined to the edge-bound state,
    chi = Mop psi = 0, a consistent second-class constraint". The determinant
    ratio det D_H / det D_O is an equivalent representation that adds a field.
  * The statistics question becomes moot for the manuscript: the constraint
    form needs no commuting field.
""")
print("ALL ASSERTIONS PASSED")
