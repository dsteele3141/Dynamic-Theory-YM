#!/usr/bin/env sage
# ---------------------------------------------------------------------------
# SOURCE: builds on su2_from_5d.sage (Williams' 8x8 = blocks A + B related by
# charge conjugation; edge projector P+ = (1 + i gamma^4)/2 common to both;
# block A zero mode left, block B zero mode right: the lepton doublet, Q6),
# bulk_mode_cancellation.sage (the opposite hand O cancels the continuum if it has
# COMMUTING statistics; O is the chosen hand H mirrored along the mass axis).
#
# charge_conjugation_route.sage                       [A] (assertion-hardened)
#
# QUESTION. Does DT's charge conjugation supply the opposite-hand field O, and with
# it the commuting statistics that would make Q20 derived?
#
#   [A] the 5D charge conjugation C (C conj(G_j) C^-1 = -G_j) swaps blocks A <-> B
#       and KEEPS the edge condition P+: it maps H_A to H_B (the lepton doublet), not to O
#   [B] the mass-axis reflection S (S G_mu S^-1 = G_mu, S G_4 S^-1 = -G_4) also swaps
#       the blocks and FLIPS the edge P+ <-> P-
#   [C] hence C S (charge conjugation x mass-axis reflection, "CP4") maps H_A to O_A
#       within one block: the structural origin of the exact mirror matching
#   [D] none of C, S, CS changes statistics: the route supplies the mirror field's
#       EQUATIONS and quantum numbers, not its commuting statistics
# Supplementary Materials: step [P2], Sec. S5 (code index: Sec. S6).
# ---------------------------------------------------------------------------

from sage.all import *

def check(cond, label):
    print("  [%s] %s" % ("PASS" if cond else "FAIL", label))
    assert cond, "ASSERTION FAILED: " + label

print("=" * 74)
print("charge_conjugation_route.sage -- does C supply the cancelling field?")
print("=" * 74)

# ---- Williams' 8x8, exactly as su2_from_5d.sage --------------------------------
K = CyclotomicField(4); i_ = K.gen()
I2, Z2, Z4 = identity_matrix(K, 2), zero_matrix(K, 2), zero_matrix(K, 4)
s = [matrix(K, [[0, 1], [1, 0]]), matrix(K, [[0, -i_], [i_, 0]]), matrix(K, [[1, 0], [0, -1]])]
B = lambda a, b, c, d: block_matrix([[a, b], [c, d]], subdivide=False)
beta = B(I2, Z2, Z2, -I2); alph = [B(Z2, si, si, Z2) for si in s]
Amat = B(Z2, i_ * I2, -i_ * I2, Z2); bT = B(beta, Z4, Z4, beta)
aT = [B(Z4, a, a, Z4) for a in alph] + [B(Amat, Z4, Z4, Amat)]
G = [bT] + [-bT * a for a in aT]                       # Williams Eq 111
eta = [1, -1, -1, -1, -1]
I8 = identity_matrix(K, 8)
check(all(G[j] * G[k] + G[k] * G[j] == (2 * eta[j] if j == k else 0) * I8
          for j in range(5) for k in range(5)), "Williams' 8x8: 5D Clifford algebra")
Gam = G[0] * G[1] * G[2] * G[3] * G[4]
PA, PB = (I8 + Gam) / 2, (I8 - Gam) / 2                 # the two inequivalent blocks
Pp, Pm = (I8 + i_ * G[4]) / 2, (I8 - i_ * G[4]) / 2     # edge: H keeps P+, O keeps P-
cj = lambda X: X.apply_map(lambda z: z.conjugate())

def solve_intertwiner(eqs):
    """all 8x8 X with X * A_j - s_j * B_j * X = 0 for (A_j, B_j, s_j) in eqs"""
    n = 8; rows = []
    for Aj, Bj, sj in eqs:
        for a in range(n):
            for b in range(n):
                r = [K(0)] * (n * n)
                for c in range(n):
                    r[a * n + c] += Aj[c, b]          # (X A)_{ab} = sum_c X_{ac} A_{cb}
                    r[c * n + b] -= sj * Bj[a, c]     # (B X)_{ab} = sum_c B_{ac} X_{cb}
                rows.append(r)
    ker = matrix(K, rows).right_kernel().basis()
    return [matrix(K, n, n, list(v)) for v in ker]

# ============================================================ [A]
print("\n[A] Charge conjugation C: C conj(G_j) C^-1 = -G_j (psi^c = C psi* solves the")
print("    Dirac equation with the same M and opposite charge)")
Cs = solve_intertwiner([(cj(G[j]), G[j], -1) for j in range(5)])
check(len(Cs) >= 1, "C exists (dimension of solutions: %d)" % len(Cs))
C = Cs[0]
check(C.det() != 0 and all(C * cj(G[j]) * C.inverse() == -G[j] for j in range(5)), "C invertible and correct")
check(all(X * cj(PA) == PB * X and X * cj(Pp) == Pp * X for X in Cs),
      "EVERY solution C swaps the blocks A <-> B and KEEPS the edge condition P+ (the hand)")
print("    => C maps H_A (block A, edge P+) to H_B: the lepton-doublet partner of")
print("       su2_from_5d [D] -- a physical field DT already uses (Q6, Q19), not O.")
print("       C also maps O_A to O_B: the opposite hand would form its own doublet.")

# ============================================================ [B]
print("\n[B] Mass-axis reflection S: S G_mu S^-1 = G_mu (mu = 0..3), S G_4 S^-1 = -G_4")
Ss = solve_intertwiner([(G[j], G[j], 1) for j in range(4)] + [(G[4], G[4], -1)])
check(len(Ss) >= 1, "S exists")
S = Ss[0]
check(S.det() != 0 and S * G[4] * S.inverse() == -G[4], "S invertible and flips gamma^4")
check(all(X * PA == PB * X and X * Pp == Pm * X for X in Ss),
      "EVERY solution S swaps the blocks (one reflection exchanges the two 5D irreps) and FLIPS the edge P+ <-> P-")

# ============================================================ [C]
print("\n[C] CP4 = C S (antilinear): within ONE block, chosen hand -> opposite hand")
CS = C * cj(S)
check(CS * cj(PA) * CS.inverse() == PA and CS * cj(PB) * CS.inverse() == PB,
      "CS keeps each block")
check(CS * cj(Pp) * CS.inverse() == Pm, "CS maps the edge P+ to P-: H_A -> O_A")
check(all(CS * cj(G[j]) * CS.inverse() == -G[j] for j in range(4))
      and CS * cj(G[4]) * CS.inverse() == G[4],
      "CS = charge conjugation (4D part) x reflection of the mass axis")
print("    So the opposite-hand field O is the CP4 image of the chosen field H. This")
print("    is the structural reason for the exact matching of bulk_mode_cancellation")
print("    [B] and [F]: every coupling invariant under CP4 is identical for H and O,")
print("    and DT's y-independent gauge, Higgs and gravitational couplings are.")

# ============================================================ [D]
print("\n[D] Statistics")
print("    C, S and CS act on one-particle wavefunctions; on fields they map psi to")
print("    C psi*, S psi, ... and preserve canonical ANTIcommutators {psi, psi^dag} = 1.")
print("    A commuting O cannot be obtained from H by any of them.")
# a concrete check of 'preserves the anticommutator': the induced map on the
# 8-dim one-particle space is unitary up to scale, so {Cpsi, (Cpsi)^dag} ~ 1
check((C * C.conjugate_transpose()).is_scalar((C * C.conjugate_transpose())[0, 0]) and
      (S * S.conjugate_transpose()).is_scalar((S * S.conjugate_transpose())[0, 0]),
      "C and S are unitary up to scale: they map anticommuting fields to anticommuting fields")

print("""
NET.
  * DT's charge conjugation C swaps Williams' two blocks and KEEPS the edge
    condition: it maps the chosen field of block A to the chosen field of block B,
    the lepton-doublet partner (Q6). It does not produce the opposite hand.
  * The mass-axis reflection S flips the edge condition (and also swaps blocks);
    combined, CP4 = C S maps the chosen hand to the opposite hand WITHIN a block.
    That explains bulk_mode_cancellation [B], [F]: H and O are CP4 images, so all
    of DT's CP4-invariant couplings (gauge, Higgs, gravity) match exactly.
  * None of these maps changes statistics. The charge-conjugation route supplies
    the cancelling field's equations and quantum numbers (O_A, O_B form a doublet
    like H_A, H_B), NOT its commuting statistics. Verdict: NO (Q20 not derived).
  * Remaining candidate: u4 = 0 as a FERMIONIC gauge constraint, whose
    Faddeev-Popov ghosts would be commuting spinors (route B of the plan).
""")
print("ALL ASSERTIONS PASSED")
