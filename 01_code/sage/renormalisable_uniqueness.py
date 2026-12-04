#!/usr/bin/env python3
"""renormalisable_uniqueness.py -- the Lovelock analogue for DT's Standard-Model sector.

Lovelock: in four dimensions the only divergence-free symmetric 2-tensor built from the
metric and its first two derivatives is a G_{mu nu} + b g_{mu nu}: two constants (G_N,
Lambda). Analogue here: given DT's gauge group SU(3)xSU(2)xU(1), DT's field content per
generation (Q, u^c, d^c, L, e^c as left-handed Weyl fields, anomaly-fixed hypercharges,
three generations), the adopted Higgs doublet H (Y = 1/2), Lorentz invariance and
renormalisability (mass dimension <= 4), the most general Lagrangian is the Standard
Model Lagrangian, with 19 physical parameters plus a vacuum energy.

Method (exact, no tables):
  1. every field is a weight multiset of SU(3) x SU(2)_w x U(1)_Y x SU(2)_L x SU(2)_R
     (Lorentz = SU(2)_L x SU(2)_R); weights of SU(N) irreps from Gelfand-Tsetlin patterns;
  2. a monomial with k copies of one field carries Sym^k (boson) or Lambda^k (fermion,
     Grassmann) of that field's full representation; generations are distinct fields;
  3. the number of invariants is the multiplicity of the trivial representation, from the
     Racah formula n_0 = sum_w eps(w) m(rho - w rho), with Y = 0;
  4. all monomials of dimension <= 4 in {H, H^dag, psi, psi^dag, F^+, F^-, D} are
     enumerated (D = covariant derivative, a (1/2,1/2) singlet; one structure per class
     up to integration by parts, see the notes at the D classes);
  5. physical parameters = real parameters minus the rank of the field-redefinition
     action (kinetic normalisation, U(3)^5 flavour rotations with their anomalous
     shifts of theta_2, theta_3), computed numerically at random generic couplings.
Run: python3 renormalisable_uniqueness.py   (numpy only)
"""
from fractions import Fraction as Fr
from itertools import permutations, product, combinations, combinations_with_replacement
from collections import Counter, defaultdict
import numpy as np

CHECKS = 0


def check(cond, msg):
    global CHECKS
    assert cond, msg
    CHECKS += 1
    print("  ok:", msg)


# ---------------------------------------------------------------- group theory
def gt_weights(top):
    """Weights (occupation vectors n) of the U(N) irrep with highest weight `top`."""
    N = len(top)
    out = []

    def rec(row, rows):
        if len(row) == 1:
            rs = rows + [row]
            sums = [sum(r) for r in reversed(rs)]          # sums[k] = sum of the row of length k+1
            out.append(tuple([sums[0]] + [sums[k] - sums[k - 1] for k in range(1, N)]))
            return
        for nxt in product(*[range(row[i + 1], row[i] + 1) for i in range(len(row) - 1)]):
            rec(tuple(nxt), rows + [row])

    rec(tuple(top), [])
    return out


def irrep(dynkin):
    """Dynkin-label weights of the SU(N) irrep with Dynkin labels `dynkin` (N-1 labels)."""
    N = len(dynkin) + 1
    top = [sum(dynkin[i:]) for i in range(N - 1)] + [0]
    return [tuple(n[i] - n[i + 1] for i in range(N - 1)) for n in gt_weights(top)]


def perm_sign(p):
    s, p = 1, list(p)
    for i in range(len(p)):
        while p[i] != i:
            j = p[i]
            p[i], p[j] = p[j], p[i]
            s = -s
    return s


def weyl_shifts(N):
    """(rho - w rho in Dynkin labels, eps(w)) for w in S_N."""
    rho = list(range(N - 1, -1, -1))
    out = []
    for p in permutations(range(N)):
        wr = [rho[p[i]] for i in range(N)]
        d = [rho[i] - wr[i] for i in range(N)]
        out.append((tuple(d[i] - d[i + 1] for i in range(N - 1)), perm_sign(p)))
    return out


# full weight = (su3 a, su3 b, su2w, Y, su2L, su2R)
SH3, SH2 = weyl_shifts(3), weyl_shifts(2)
SHIFTS = []
for (s3, e3), (s2, e2), (sl, el), (sr, er) in product(SH3, SH2, SH2, SH2):
    SHIFTS.append(((s3[0], s3[1], s2[0], Fr(0), sl[0], sr[0]), e3 * e2 * el * er))


def n_invariants(weights):
    m = Counter(weights)
    return sum(e * m.get(s, 0) for s, e in SHIFTS)


def rep(su3=(0, 0), su2=0, Y=Fr(0), lor=(0, 0)):
    """Full weight multiset; lor = (2j_L, 2j_R), su2 = 2 x weak isospin."""
    return [(a, b, w, Fr(Y), l, r) for (a, b) in irrep(su3) for (w,) in irrep((su2,))
            for (l,) in irrep((lor[0],)) for (r,) in irrep((lor[1],))]


def add(*ws):
    return tuple(sum(x) for x in zip(*ws))


def tensor(A, B):
    return [add(a, b) for a in A for b in B]


def power(W, k, fermion):
    """Sym^k (bosons) or Lambda^k (Grassmann fermions) of the weight multiset W."""
    idx = combinations(range(len(W)), k) if fermion else combinations_with_replacement(range(len(W)), k)
    zero = (0, 0, 0, Fr(0), 0, 0)
    return [add(zero, *[W[i] for i in c]) if c else zero for c in idx]


def conj(W):
    """Complex conjugate: gauge weights negated, (j_L, j_R) -> (j_R, j_L)."""
    return [(-a, -b, -w, -Y, r, l) for (a, b, w, Y, l, r) in W]


print("1. Group-theory engine")
check(n_invariants(tensor(rep(su3=(1, 0)), rep(su3=(0, 1)))) == 1, "3 x 3bar has one singlet")
check(n_invariants(tensor(tensor(rep(su3=(1, 0)), rep(su3=(1, 0))), rep(su3=(1, 0)))) == 1, "3 x 3 x 3 has one singlet (epsilon)")
check(n_invariants(tensor(rep(su3=(1, 1)), rep(su3=(1, 1)))) == 1, "8 x 8 has one singlet")
check(n_invariants(tensor(rep(su3=(1, 1)), tensor(rep(su3=(1, 1)), rep(su3=(1, 1))))) == 2, "8 x 8 x 8 has two singlets (f and d)")
check(len(irrep((1, 1))) == 8 and len(irrep((2, 0))) == 6 and len(irrep((3, 0))) == 10, "dimensions 8, 6, 10")
check(n_invariants(power(rep(su2=1), 2, False)) == 0 and n_invariants(power(rep(su2=1), 2, True)) == 1,
      "Sym^2(2) has no singlet, Lambda^2(2) has one")
check(n_invariants(tensor(rep(lor=(1, 0)), rep(lor=(1, 0)))) == 1 and n_invariants(tensor(rep(lor=(1, 0)), rep(lor=(0, 1)))) == 0,
      "Lorentz: (1/2,0)x(1/2,0) contains a scalar, (1/2,0)x(0,1/2) does not")

# ---------------------------------------------------------------- DT's content
GEN = 3
FERM = {  # left-handed Weyl fields: (su3, su2, Y)   [Y_Q = 1/(2Nc) etc., anomaly-fixed]
    "Q": ((1, 0), 1, Fr(1, 6)),
    "u": ((0, 1), 0, Fr(-2, 3)),
    "d": ((0, 1), 0, Fr(1, 3)),
    "L": ((0, 0), 1, Fr(-1, 2)),
    "e": ((0, 0), 0, Fr(1)),
}
FIELDS = []  # (name, type, dim(x2), fermion?, weights)
for t, (s3, s2, Y) in FERM.items():
    for g in range(1, GEN + 1):
        W = rep(s3, s2, Y, (1, 0))
        FIELDS.append((f"{t}{g}", t, 3, True, W))
        FIELDS.append((f"{t}{g}~", t + "~", 3, True, conj(W)))
HW = rep((0, 0), 1, Fr(1, 2))
FIELDS += [("H", "H", 2, False, HW), ("H~", "H~", 2, False, conj(HW))]
for gname, adj in (("G", dict(su3=(1, 1))), ("W", dict(su2=2)), ("B", {})):
    FIELDS.append((gname + "+", "F", 4, False, rep(lor=(2, 0), **adj)))
    FIELDS.append((gname + "-", "F", 4, False, rep(lor=(0, 2), **adj)))
FIELDS.append(("D", "D", 2, False, rep(lor=(1, 1))))

print("\n2. DT's content")
check(sum(len(f[4]) for f in FIELDS if f[1] in FERM) == 2 * GEN * 15, "15 Weyl fields x 2 components x 3 generations")
Ysum = sum(Y * len(rep(s3, s2)) for s3, s2, Y in FERM.values())
Ycub = sum(Y ** 3 * len(rep(s3, s2)) for s3, s2, Y in FERM.values())
check(Ysum == 0 and Ycub == 0, "gravitational and cubic hypercharge anomalies vanish")
check([FERM[t][2] for t in "QudLe"] == [Fr(1, 6), Fr(-2, 3), Fr(1, 3), Fr(-1, 2), 1],
      "charges as in Electroweak.lean (anomaly_free_three)")
check(n_invariants(tensor(FERM_W := rep(lor=(1, 0)), conj(FERM_W))) == 0, "psi psi~ is not a Lorentz scalar without D")


# ---------------------------------------------------------------- enumeration
def monomials(maxdim2=8):
    out = []

    def rec(i, d, chosen):
        if i == len(FIELDS):
            out.append(tuple(chosen))
            return
        f = FIELDS[i]
        k = 0
        while d + k * f[2] <= maxdim2:
            rec(i + 1, d + k * f[2], chosen + ([(i, k)] if k else []))
            k += 1
            if f[3] and k > 2:
                break

    rec(0, 0, [])
    return out


def invariants_of(mono):
    W = [(0, 0, 0, Fr(0), 0, 0)]
    for i, k in mono:
        W = tensor(W, power(FIELDS[i][4], k, FIELDS[i][3]))
    return n_invariants(W)


print("\n3. Every Lorentz-scalar gauge invariant of dimension <= 4")
bycls = Counter()
detail = defaultdict(Counter)
monos = monomials()
for mono in monos:
    if mono and all(FIELDS[i][1] == "D" for i, _ in mono):
        continue  # derivatives acting on nothing
    n = invariants_of(mono)
    if n:
        key = " ".join(sorted((FIELDS[i][1] + (f"^{k}" if k > 1 else "")) for i, k in mono)) or "1"
        bycls[key] += n
        detail[key][" ".join(FIELDS[i][0] + (f"^{k}" if k > 1 else "") for i, k in mono)] += n
print(f"  {len(monos)} monomials of dimension <= 4 enumerated")
for k in sorted(bycls):
    print(f"    {k:22s} {bycls[k]:3d}")

expected = {
    "1": 1,                                   # vacuum energy
    "H H~": 1, "H^2 H~^2": 1,                 # mu^2, lambda
    "F^2": 6,                                 # G+G+, G-G-, W.., B.. = 3 kinetic + 3 theta
    "D H H~": 0,
    "D^2 H H~": 1,                            # |DH|^2 (one structure mod total derivatives)
    "H Q u": 9, "H~ Q~ u~": 9,                # Yukawas Y_u, and h.c.
    "H~ Q d": 9, "H Q~ d~": 9,                # Y_d
    "H~ L e": 9, "H L~ e~": 9,                # Y_e
}
for t in FERM:
    expected[" ".join(sorted(["D", t, t + "~"]))] = GEN * GEN   # kinetic matrices Z_ij
check({k: v for k, v in bycls.items() if v} == {k: v for k, v in expected.items() if v},
      "the invariants are exactly the Standard-Model terms (and nothing else)")
check(not any(len(k.split()) <= 2 and any(t in k for t in FERM) and "D" not in k for k in bycls)
      and not any(k.replace("^2", "").split() in ([t, t] for t in FERM) for k in bycls),
      "no fermion mass term psi psi (Dirac or Majorana): DT's content is chiral")
check(sum(v for k, v in bycls.items() if k.startswith("H") and ("Q" in k or "L" in k)) == 54,
      "54 complex Yukawa structures = 27 + h.c.: three 3x3 matrices Y_u, Y_d, Y_e")
check(not any(k in bycls for k in ("H", "H H", "H^2", "H^3", "H^2 H~", "H H~^2", "H^4", "H^3 H~")),
      "no odd or hypercharged scalar potential term: V = mu^2|H|^2 + lambda|H|^4")
check(not any("F H" in k or ("F" in k and ("Q" in k or "L" in k)) for k in bycls),
      "no F|H|^2 or dimension-4 dipole: gauge fields enter only through F^2 and D")

# Lorentz/Bose checks on the D classes: D Q Q~ is one structure per (i,j), D^2 H H~ one
check(detail["D Q Q~"]["Q1 Q1~ D"] == 1 and detail["D Q Q~"]["Q1 Q2~ D"] == 1, "kinetic: one structure psi~_j sigma.D psi_i per (i,j)")

print("\n4. Beyond dimension 4 (contrast): what renormalisability forbids")
L1, L2 = [i for i, f in enumerate(FIELDS) if f[0] in ("L1", "L2")]
Hi = [i for i, f in enumerate(FIELDS) if f[0] == "H"][0]
nW = sum(invariants_of(((a, 2), (Hi, 2))) for a in [i for i, f in enumerate(FIELDS) if f[0] in ("L1", "L2", "L3")])
nW += sum(invariants_of(tuple(sorted([(a, 1), (b, 1), (Hi, 2)]))) for a, b in combinations(
    [i for i, f in enumerate(FIELDS) if f[0] in ("L1", "L2", "L3")], 2))
check(nW == 6, "dimension 5: the Weinberg operator LLHH, a symmetric 3x3 matrix (6 complex) -- excluded")
N = rep((0, 0), 0, Fr(0), (1, 0))
check(n_invariants(power(N, 2, True)) == 1, "a gauge-singlet fermion (absent in DT) would allow a Majorana mass: content matters")

# ---------------------------------------------------------------- parameters
print("\n5. Physical parameters")
rng = np.random.default_rng(20261121)


def herm_basis(n=3):
    B = []
    for i in range(n):
        E = np.zeros((n, n), complex); E[i, i] = 1; B.append(E)
    for i in range(n):
        for j in range(i + 1, n):
            E = np.zeros((n, n), complex); E[i, j] = E[j, i] = 1; B.append(E)
            E = np.zeros((n, n), complex); E[i, j] = 1j; E[j, i] = -1j; B.append(E)
    return B


HB = herm_basis()
# anomaly coefficients for theta shifts under psi_f -> exp(i A_f) psi_f: 2 T(R) x (other dims)
C3 = {"Q": 1, "u": Fr(1, 2), "d": Fr(1, 2), "L": 0, "e": 0}
C2 = {"Q": Fr(3, 2), "u": 0, "d": 0, "L": Fr(1, 2), "e": 0}


def action_matrix(Yu, Yd, Ye, with_theta=True):
    cols = []
    for f in FERM:
        for E in HB:
            A = {g: np.zeros((3, 3), complex) for g in FERM}
            A[f] = E
            dYu = 1j * (A["Q"].T @ Yu + Yu @ A["u"])
            dYd = 1j * (A["Q"].T @ Yd + Yd @ A["d"])
            dYe = 1j * (A["L"].T @ Ye + Ye @ A["e"])
            v = np.concatenate([np.r_[d.real.ravel(), d.imag.ravel()] for d in (dYu, dYd, dYe)])
            if with_theta:
                tr = np.trace(E).real
                v = np.r_[v, float(C2[f]) * tr, float(C3[f]) * tr]
            cols.append(v)
    return np.array(cols).T


def charges_vec(q):  # a U(1) generator with charge q[f] on every generation of f
    return np.concatenate([[q[f] if k < 3 else 0 for k in range(9)] for f in FERM])  # diag entries first


ranks, ranks_nt = [], []
for _ in range(5):
    Ys = [rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)) for _ in range(3)]
    M = action_matrix(*Ys)
    Mn = action_matrix(*Ys, with_theta=False)
    ranks.append(np.linalg.matrix_rank(M, tol=1e-9))
    ranks_nt.append(np.linalg.matrix_rank(Mn, tol=1e-9))
    Bv = charges_vec({"Q": 1 / 3, "u": -1 / 3, "d": -1 / 3, "L": 0, "e": 0})
    check(np.allclose(Mn @ Bv, 0), "baryon number leaves every Yukawa invariant (accidental)")
    Lv = charges_vec({"Q": 0, "u": 0, "d": 0, "L": 1, "e": -1})
    check(np.allclose(Mn @ Lv, 0), "lepton number leaves every Yukawa invariant (accidental; per family in the mass basis)")
    break
check(ranks_nt[0] == 45 - 4, "U(3)^5 (45 generators) acts on the Yukawas with rank 41: unbroken B, L_e, L_mu, L_tau")
for _ in range(4):
    Ys = [rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)) for _ in range(3)]
    ranks.append(np.linalg.matrix_rank(action_matrix(*Ys), tol=1e-9))
    ranks_nt.append(np.linalg.matrix_rank(action_matrix(*Ys, with_theta=False), tol=1e-9))
check(len(set(ranks)) == 1 and len(set(ranks_nt)) == 1, "ranks are generic (five random coupling points)")
check(ranks[0] == 42, "with the anomalous theta shifts the rank is 42: B+L rotates theta_2 away")
B_th3 = 3 * (C3["Q"] * Fr(1, 3) + C3["u"] * Fr(-1, 3) + C3["d"] * Fr(-1, 3))
B_th2 = 3 * (C2["Q"] * Fr(1, 3))
L_th2 = 3 * C2["L"] * 1
check(B_th3 == 0 and B_th2 == L_th2 == Fr(3, 2), "B and L shift theta_2 equally (3/2), theta_3 not at all: B-L is exact, B+L removes theta_2")

flav = 54 + 2 - ranks[0]          # Yukawas + theta_2 + theta_3 minus removable
yuk_masses_mixing = 54 - ranks_nt[0]
check(yuk_masses_mixing == 13, "13 Yukawa parameters: 6 quark masses, 3 lepton masses, 3 CKM angles + 1 phase")
check(flav == 14, "14 = 13 + theta-bar (theta_3 - arg det Y_u Y_d)")
gauge = 3          # g_3, g_2, g' (F^2 normalisations); theta_Y is a total derivative without U(1) instantons
higgs = 2          # mu^2, lambda (|DH|^2 normalised by rescaling H)
total = gauge + higgs + flav
check(total == 19, "19 physical parameters: the Standard Model's")
print("  + 1 vacuum energy (the constant term), which couples only through gravity: DT's Lambda")
check(sum(expected.values()) - 1 == 1 + 1 + 6 + 1 + 54 + 45, "bookkeeping of the enumerated invariants")

print(f"\nALL {CHECKS} CHECKS PASSED")
