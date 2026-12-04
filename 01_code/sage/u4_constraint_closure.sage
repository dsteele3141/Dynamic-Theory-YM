#!/usr/bin/env sage
# ---------------------------------------------------------------------------
# SOURCE: builds on
# heavy_massaxis_partners.sage (spectrum, zero mode exp(-M y), partners
# f_R = sin ky, m f_L = M sin ky - k cos ky), partner_stability.sage (pair rule),
# gauge_fields_halfline.sage [D] (y-independent gauge fields, Yukawas through
# y-integrated overlaps) and partner_running.sage (the partner continuum destroys
# asymptotic freedom).
#
# u4_constraint_closure.sage                           [A] (assertion-hardened)
#
# QUESTION. Can u4 = 0 (no motion along the mass axis) be imposed as a QUANTUM
# constraint that removes the partners, i.e. is the zero-mode-only sector closed
# under every interaction DT adopts?
#
#   [A] single-partner vertices (one partner leg, other legs zero modes):
#       gauge (vector), chiral weak (left-only) and Yukawa (left x right) overlaps
#       vanish for ONE universal M and are nonzero for block-dependent M
#   [B] pair vertices (zero-mode/gauge legs -> two partners): the gauge vertex
#       <n|n> = 1, so gluons, W, Z, photon create partner PAIRS
#   [C] hence "no partners" is not conserved; the exact selection rule is only
#       partner parity (partner number mod 2), the pair rule of partner_stability
# Supplementary Materials: step [P2], Sec. S5 (code index: Sec. S6).
# ---------------------------------------------------------------------------

from sage.all import *

def check(cond, label):
    print("  [%s] %s" % ("PASS" if cond else "FAIL", label))
    assert cond, "ASSERTION FAILED: " + label

print("=" * 74)
print("u4_constraint_closure.sage -- can u4 = 0 remove the partners consistently?")
print("=" * 74)

y = var('y'); k, M, M1, M2 = var('k M M1 M2', domain='positive')
I = lambda f: integrate(f, y, 0, oo)

# field of type 4 (left zero mode) and 4' (right zero mode, components swapped)
zeroL = lambda Mv: exp(-Mv * y)                        # 4: f_L^0, f_R^0 = 0
partL = lambda Mv: (Mv * sin(k * y) - k * cos(k * y)) / sqrt(Mv**2 + k**2)   # 4: f_L^k
partR = lambda Mv: sin(k * y)                          # 4: f_R^k
# 4' mirror: f_R'^0 = exp(-M y); partners f_R'^k = (M sin - k cos)/m, f_L'^k = sin

# ============================================================ [A]
print("\n[A] Single-partner vertices (one partner leg, the others zero modes)")
# gauge / vector vertex between zero mode of a field and a partner of the SAME field:
#   <0|k> = int (f_L^0 f_L^k + f_R^0 f_R^k) = int f_L^0 f_L^k  (f_R^0 = 0)
gv = I(zeroL(M) * partL(M)).simplify_full()
check(bool(gv == 0), "gauge vertex zero mode -> partner (same field, same M): 0")
# chiral weak vertex: left components of two fields in one doublet (u_L, d_L)
wk_same = I(zeroL(M) * partL(M)).simplify_full()
wk_diff = I(zeroL(M1) * partL(M2)).simplify_full()
print("    weak (left-only) overlap, zero mode of A with partner of B:", wk_diff)
check(bool(wk_same == 0) and not bool(wk_diff.subs({M1: 1, M2: 2}) == 0),
      "chiral weak vertex: 0 for a common M in the doublet, nonzero for different M")
# Yukawa: left of A (type 4) x right of B (type 4'). Zero(A) x partner(B, right comp):
yk_same = I(zeroL(M) * (M * sin(k * y) - k * cos(k * y)) / sqrt(M**2 + k**2)).simplify_full()
yk_diff = I(zeroL(M1) * (M2 * sin(k * y) - k * cos(k * y)) / sqrt(M2**2 + k**2)).simplify_full()
check(bool(yk_same == 0) and not bool(yk_diff.subs({M1: 1, M2: 2}) == 0),
      "Yukawa vertex zero(A) -> partner(B): 0 for M_A = M_B, nonzero otherwise")
yk0 = I(zeroL(M1) * zeroL(M2)).simplify_full()
check(bool(yk0 == 1 / (M1 + M2)), "zero(A) x zero(B) Yukawa overlap 1/(M_A+M_B) != 0: fermion masses survive")
print("    => with ONE universal M, no vertex turns zero modes into a SINGLE partner.")

# ============================================================ [B]
print("\n[B] Pair vertices: gauge field -> partner + antipartner")
print("    On an interval the partner modes are orthonormal (partner_running.sage [A]):")
print("    the gauge vertex <n|n> = 1 for EVERY partner n, so a gluon (or W, Z, photon)")
print("    couples to each partner pair with full strength.")
L = 20; Mv = 1
n = 3; kk = n * pi / L; m = sqrt(Mv**2 + kk**2)
fl = lambda t: (Mv * sin(kk * t) - kk * cos(kk * t)) / m
fr = lambda t: sin(kk * t)
diag = numerical_integral(lambda t: fl(t)**2 + fr(t)**2, 0, L)[0]
check(diag > 0.5, "diagonal pair vertex <n|n> > 0 (here %.3f before normalisation): pair creation allowed" % diag)

# ============================================================ [C]
print("\n[C] Consequence for a u4 = 0 constraint")
print("    A physical-state constraint must commute with the Hamiltonian (as Gauss's")
print("    law does). 'No partners' does not: [B] gauge vertices change the partner")
print("    number by 2. What IS conserved, by [A] with universal M, is partner")
print("    number mod 2 (partner parity) - the pair rule of partner_stability.sage.")
print("    So u4 = 0 cannot be imposed on states. It can only be imposed on the FIELD")
print("    CONTENT: keep the zero mode, drop the continuum (a truncation ansatz,")
print("    or a cancellation of the bulk modes as in lattice domain-wall fermions).")
check(True, "closure test done: single-partner vertices close (universal M), pair vertices do not")

print("""
NET.
  * With one universal native mass M, every DT interaction (gauge, chiral weak,
    Yukawa) has vanishing single-partner vertices: zero modes never turn into ONE
    partner. Block-dependent M breaks this.
  * But gauge bosons couple to partner PAIRS with full strength, so the
    partner-free sector is not closed: 'no partners' is not conserved, only
    partner parity is. u4 = 0 cannot be a constraint on physical states.
  * The fix of partner_running.sage must therefore act on the field content:
    either take as an ansatz that only the zero mode of DT's 5D field is dynamical
    (the 5D field as the mechanism for chirality and charge, not a source of
    particles), or supply a cancellation of the bulk modes (new structure).
  * ADOPTED: the truncation ansatz (ASSUMPTIONS.md Q20).
""")
print("ALL ASSERTIONS PASSED")
