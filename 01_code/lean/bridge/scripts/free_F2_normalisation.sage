# Free Euclidean gauge field (per colour): <A_mu(x) A_nu(0)> = delta_{mu nu} D(x), D = 1/(4 pi^2 x^2)
# (Feynman gauge; correlators of F are gauge independent).
# Compute <O(x) O(0)> for O = F^a_{mu nu} F^a_{mu nu} (sum over mu, nu, a), connected, and find
# kappa with <(kappa O)(x) (kappa O)(0)> = 3 dim / (pi^4 |x|^8)  (YM's O_free normalisation).
x = vector(SR, var('x0 x1 x2 x3'))
r = var('r', domain='positive')
X2 = sum(xi^2 for xi in x)
D = 1/(4*pi^2*X2)
d2 = [[diff(D, x[m], x[n]) for n in range(4)] for m in range(4)]   # d_m d_n D
dl = lambda a, b: 1 if a == b else 0
def G(m, n, p, s):   # <F_{mn}(x) F_{ps}(0)> for one colour
    return -(dl(n,s)*d2[m][p] - dl(n,p)*d2[m][s] - dl(m,s)*d2[n][p] + dl(m,p)*d2[n][s])
pt = {x[0]: 0, x[1]: 0, x[2]: 0, x[3]: r}
S = sum(G(m,n,p,s).subs(pt)^2 for m in range(4) for n in range(4) for p in range(4) for s in range(4))
dim = var('dim')
OO = (2*dim*S).simplify_full()          # Wick: <F^2 F^2>_c = 2 * sum_ab sum (G delta_ab)^2 = 2 dim sum G^2
print("<F^aF^a(x) F^bF^b(0)>_free =", OO)
kappa2 = (3*dim/(pi^4*r^8) / OO).simplify_full()
print("kappa^2 =", kappa2, " -> kappa =", sqrt(kappa2).simplify_full())
print("DT Lagrangian density (1/4) F^aF^a has <..> =", (OO/16).simplify_full())
