# Numerical cross-check of DTYM.Wilson.plaquette_term (N = 3) and beta = 6/g^2.
set_random_seed(2026)
import random
random.seed(int(2026))
def rand_su3(scale):
    A = matrix(CDF, 3, 3, [CDF(random.gauss(0,1), random.gauss(0,1)) for _ in range(9)])
    X = (A - A.conjugate_transpose())/2
    X = X - (X.trace()/3)*identity_matrix(CDF,3)
    return scale * X / X.norm('frob')
worst = 0; viol = 0
for scale in [1e-3, 1e-2, 0.1, 0.5, 1, 2, 5, 20]:
    for _ in range(200):
        X = rand_su3(scale)
        s = -(X*X).trace().real()
        E = 1 - X.exp().trace().real()/3
        R = abs(E - s/6); bound = s^2/72
        if R > bound*(1+1e-9) + 1e-15: viol += 1
        if bound > 0: worst = max(worst, R/bound)
print("violations:", viol, " max R/bound:", RR(worst))
# beta matching: beta*E vs a^4 * (-(1/g^2) tr F^2) as a -> 0
g = 1.3; F = rand_su3(1.0); beta = 6/g^2
for a in [0.5, 0.2, 0.1, 0.05]:
    X = a^2*F
    lhs = beta*(1 - X.exp().trace().real()/3); rhs = a^4*(-(1/g^2)*(F*F).trace().real())
    print("a=%.2f  rel.diff=%.3e" % (a, abs(lhs-rhs)/abs(rhs)))
assert viol == 0
print("ALL ASSERTIONS PASSED")
