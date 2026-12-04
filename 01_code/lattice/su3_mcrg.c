/* su3_mcrg.c -- Monte Carlo renormalisation group for SU(3) Wilson-action lattice gauge theory
 * (DT-YM paper, numerical part of the attack on hypothesis H).
 *
 * Generates configurations on an L^4 periodic lattice at Wilson coupling beta, blocks them
 * repeatedly by a factor 2 (gauge-covariant Swendsen blocking), and at every blocking level
 * measures the effective couplings of a truncated action
 *     S_eff = - sum_i (beta_i / 3) sum_{loops C of type i} Re tr U_C,
 *     i = 0: 1x1 plaquette, 1: 1x2 rectangle, 2: 2x2 square,
 * with the Schwinger-Dyson (Haar integration by parts) identities, one per test loop type k:
 *     16 < Re tr(U B_k) > = sum_i beta_i < G(U B_k, U A_i) >,
 * where A_i, B_k are the sums of staples of the loops of type i, k through a link U and
 *     G(X, Y) = sum_a Im tr(lambda_a X) Im tr(lambda_a Y)
 *             = Re[tr X Y^+ - tr X conj(tr Y)/3] - Re[tr X Y - tr X tr Y / 3]   (Gell-Mann lambda_a).
 * On the unblocked lattice the identities return (beta, 0, 0): this is the validation.
 * The blocked couplings are compared with the window in which a mass gap is proved in Lean
 * (Wilson beta < 3/19).
 *
 * Blocking: V(y, mu) = P_SU3[ U(x,mu) U(x+mu,mu)
 *                         + c sum_{nu != mu, +-} U(x,nu) U(x+nu,mu) U(x+nu+mu,mu) U(x+2mu,nu)^+ ],  x = 2y.
 *
 * Several blocking parameters c can be given (comma-separated); each gets its own chain of levels.
 *
 * Output: one line per measurement, blocking parameter and level:
 *   S meas ic lev plaq L0 L1 L2 G00 G01 G02 G10 G11 G12 G20 G21 G22     (L_k = <Re tr U B_k>, G_ki per link)
 * Level 0 (unblocked) is measured only on the first n0 measurements (it is expensive).
 *
 * Build: gcc -O3 -march=native -fopenmp -o su3_mcrg su3_mcrg.c -lm
 * Run:   ./su3_mcrg L beta nlev ntherm nmeas nsep seed [c1,c2,...] [n0] > out.txt
 */
#include <complex.h>
#include <math.h>
#include <omp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef double complex cplx;
typedef struct { cplx e[3][3]; } su3;
typedef struct { int L, V; int (*up)[4], (*dn)[4]; su3 *U; } lat;

#define NT 3 /* loop types */

/* ---------- RNG ---------- */
static inline uint64_t rotl(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static inline uint64_t nxt(uint64_t *s) {
  uint64_t r = rotl(s[1] * 5, 7) * 9, t = s[1] << 17;
  s[2] ^= s[0]; s[3] ^= s[1]; s[1] ^= s[2]; s[0] ^= s[3]; s[2] ^= t; s[3] = rotl(s[3], 45);
  return r;
}
static inline double unif(uint64_t *s) { return ((nxt(s) >> 11) + 0.5) * (1.0 / 9007199254740992.0); }
static uint64_t splitmix(uint64_t *x) {
  uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL; z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
  return z ^ (z >> 31);
}

/* ---------- SU(3) algebra ---------- */
static inline su3 mul(const su3 *a, const su3 *b) {
  su3 c;
  for (int i = 0; i < 3; i++)
    for (int j = 0; j < 3; j++)
      c.e[i][j] = a->e[i][0] * b->e[0][j] + a->e[i][1] * b->e[1][j] + a->e[i][2] * b->e[2][j];
  return c;
}
static inline su3 muld(const su3 *a, const su3 *b) { /* a b^dag */
  su3 c;
  for (int i = 0; i < 3; i++)
    for (int j = 0; j < 3; j++)
      c.e[i][j] = a->e[i][0] * conj(b->e[j][0]) + a->e[i][1] * conj(b->e[j][1]) + a->e[i][2] * conj(b->e[j][2]);
  return c;
}
static inline su3 dmul(const su3 *a, const su3 *b) { /* a^dag b */
  su3 c;
  for (int i = 0; i < 3; i++)
    for (int j = 0; j < 3; j++)
      c.e[i][j] = conj(a->e[0][i]) * b->e[0][j] + conj(a->e[1][i]) * b->e[1][j] + conj(a->e[2][i]) * b->e[2][j];
  return c;
}
static inline void acc(su3 *a, const su3 *b) {
  for (int i = 0; i < 3; i++)
    for (int j = 0; j < 3; j++) a->e[i][j] += b->e[i][j];
}
static inline cplx tr(const su3 *a) { return a->e[0][0] + a->e[1][1] + a->e[2][2]; }
static inline su3 ident(void) { su3 c; memset(&c, 0, sizeof c); c.e[0][0] = c.e[1][1] = c.e[2][2] = 1; return c; }
static inline su3 zero(void) { su3 c; memset(&c, 0, sizeof c); return c; }

static void reunit(su3 *u) {
  cplx *a = u->e[0], *b = u->e[1], *c = u->e[2];
  double n = 0;
  for (int i = 0; i < 3; i++) n += creal(a[i] * conj(a[i]));
  n = 1 / sqrt(n);
  for (int i = 0; i < 3; i++) a[i] *= n;
  cplx d = 0;
  for (int i = 0; i < 3; i++) d += conj(a[i]) * b[i];
  for (int i = 0; i < 3; i++) b[i] -= d * a[i];
  n = 0;
  for (int i = 0; i < 3; i++) n += creal(b[i] * conj(b[i]));
  n = 1 / sqrt(n);
  for (int i = 0; i < 3; i++) b[i] *= n;
  c[0] = conj(a[1] * b[2] - a[2] * b[1]);
  c[1] = conj(a[2] * b[0] - a[0] * b[2]);
  c[2] = conj(a[0] * b[1] - a[1] * b[0]);
}
static inline cplx det3(const su3 *a) {
  const cplx(*m)[3] = a->e;
  return m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0]) +
         m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]);
}
static su3 inv3(const su3 *a, cplx d) {
  const cplx(*m)[3] = a->e;
  su3 c;
  c.e[0][0] = (m[1][1] * m[2][2] - m[1][2] * m[2][1]) / d;
  c.e[0][1] = (m[0][2] * m[2][1] - m[0][1] * m[2][2]) / d;
  c.e[0][2] = (m[0][1] * m[1][2] - m[0][2] * m[1][1]) / d;
  c.e[1][0] = (m[1][2] * m[2][0] - m[1][0] * m[2][2]) / d;
  c.e[1][1] = (m[0][0] * m[2][2] - m[0][2] * m[2][0]) / d;
  c.e[1][2] = (m[0][2] * m[1][0] - m[0][0] * m[1][2]) / d;
  c.e[2][0] = (m[1][0] * m[2][1] - m[1][1] * m[2][0]) / d;
  c.e[2][1] = (m[0][1] * m[2][0] - m[0][0] * m[2][1]) / d;
  c.e[2][2] = (m[0][0] * m[1][1] - m[0][1] * m[1][0]) / d;
  return c;
}
static su3 proj_su3(su3 y) { /* unitary polar factor (scaled Newton), then det phase */
  for (int it = 0; it < 30; it++) {
    cplx d = det3(&y);
    double g = pow(cabs(d), -1.0 / 3.0);
    su3 yi = inv3(&y, d), z;
    double diff = 0;
    for (int i = 0; i < 3; i++)
      for (int j = 0; j < 3; j++) {
        z.e[i][j] = 0.5 * (g * y.e[i][j] + conj(yi.e[j][i]) / g);
        diff += cabs(z.e[i][j] - y.e[i][j]);
      }
    y = z;
    if (diff < 1e-13) break;
  }
  cplx ph = cexp(-I * carg(det3(&y)) / 3.0);
  for (int i = 0; i < 3; i++)
    for (int j = 0; j < 3; j++) y.e[i][j] *= ph;
  return y;
}

/* ---------- lattices ---------- */
static lat make_lat(int L) {
  lat a;
  a.L = L; a.V = L * L * L * L;
  a.up = malloc(sizeof(int[4]) * a.V); a.dn = malloc(sizeof(int[4]) * a.V);
  a.U = malloc(sizeof(su3) * 4 * a.V);
  for (int s = 0; s < a.V; s++) {
    int c[4] = {s % L, (s / L) % L, (s / (L * L)) % L, s / (L * L * L)};
    for (int mu = 0; mu < 4; mu++) {
      int cu[4], cd[4];
      memcpy(cu, c, sizeof c); memcpy(cd, c, sizeof c);
      cu[mu] = (c[mu] + 1) % L; cd[mu] = (c[mu] + L - 1) % L;
      a.up[s][mu] = cu[0] + L * (cu[1] + L * (cu[2] + L * cu[3]));
      a.dn[s][mu] = cd[0] + L * (cd[1] + L * (cd[2] + L * cd[3]));
    }
  }
  return a;
}

/* product of links along a path from site s; step k>0: +direction k-1, k<0: -direction -k-1 */
static su3 path(const lat *a, int s, const int *st, int n) {
  su3 P = ident();
  for (int q = 0; q < n; q++) {
    int k = st[q];
    if (k > 0) {
      su3 t = mul(&P, &a->U[s * 4 + k - 1]);
      P = t; s = a->up[s][k - 1];
    } else {
      s = a->dn[s][-k - 1];
      su3 t = muld(&P, &a->U[s * 4 - k - 1]);
      P = t;
    }
  }
  return P;
}

/* staple sum of all loops of type t through link (s, mu), oriented so that U(s,mu) * A closes them */
static su3 staple_sum(const lat *a, int s, int mu, int t) {
  su3 A = zero();
  int m = mu + 1, sp = a->up[s][mu];
  for (int nu = 0; nu < 4; nu++) {
    if (nu == mu) continue;
    for (int sg = -1; sg <= 1; sg += 2) {
      int v = sg * (nu + 1);
      if (t == 0) {
        int p[3] = {v, -m, -v};
        su3 x = path(a, sp, p, 3); acc(&A, &x);
      } else if (t == 1) {
        int p1[5] = {m, v, -m, -m, -v}, p2[5] = {v, -m, -m, -v, m}, p3[5] = {v, v, -m, -v, -v};
        su3 x = path(a, sp, p1, 5); acc(&A, &x);
        x = path(a, sp, p2, 5); acc(&A, &x);
        x = path(a, sp, p3, 5); acc(&A, &x);
      } else {
        int p1[7] = {m, v, v, -m, -m, -v, -v}, p2[7] = {v, v, -m, -m, -v, -v, m};
        su3 x = path(a, sp, p1, 7); acc(&A, &x);
        x = path(a, sp, p2, 7); acc(&A, &x);
      }
    }
  }
  return A;
}

/* fast plaquette staple for the heat bath */
static su3 staple(const lat *a, int s, int mu) {
  su3 A = zero();
  const su3 *f = a->U;
  for (int nu = 0; nu < 4; nu++) {
    if (nu == mu) continue;
    int sp = a->up[s][mu], sn = a->up[s][nu], sd = a->dn[s][nu], spd = a->dn[sp][nu];
    su3 t1 = muld(&f[sp * 4 + nu], &f[sn * 4 + mu]);
    su3 t2 = muld(&t1, &f[s * 4 + nu]);
    acc(&A, &t2);
    su3 b1 = mul(&f[sd * 4 + mu], &f[spd * 4 + nu]);
    su3 b2 = dmul(&b1, &f[sd * 4 + nu]);
    acc(&A, &b2);
  }
  return A;
}

static inline void rot_rows(su3 *u, int i, int j, cplx r00, cplx r01, cplx r10, cplx r11) {
  for (int k = 0; k < 3; k++) {
    cplx x = u->e[i][k], y = u->e[j][k];
    u->e[i][k] = r00 * x + r01 * y;
    u->e[j][k] = r10 * x + r11 * y;
  }
}
static void update_link(su3 *u, const su3 *A, double beta, uint64_t *r, int over) {
  static const int si[3] = {0, 0, 1}, sj[3] = {1, 2, 2};
  for (int sg = 0; sg < 3; sg++) {
    int i = si[sg], j = sj[sg];
    su3 W = mul(u, A);
    double a0 = creal(W.e[i][i] + W.e[j][j]) * 0.5, a3 = cimag(W.e[i][i] - W.e[j][j]) * 0.5;
    double a1 = cimag(W.e[i][j] + W.e[j][i]) * 0.5, a2 = creal(W.e[i][j] - W.e[j][i]) * 0.5;
    double k = sqrt(a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3);
    if (k < 1e-14) continue;
    a0 /= k; a1 /= k; a2 /= k; a3 /= k;
    cplx vd00 = a0 - I * a3, vd01 = -a2 - I * a1, vd10 = a2 - I * a1, vd11 = a0 + I * a3;
    cplx x00, x01, x10, x11;
    if (over) {
      x00 = vd00; x01 = vd01; x10 = vd10; x11 = vd11;
    } else {
      double alpha = 2.0 * beta * k / 3.0, x0;
      for (;;) {
        double r1 = unif(r), r2 = unif(r), r3 = unif(r), r4 = unif(r);
        double c = cos(2 * M_PI * r2), l2 = -(log(r1) + c * c * log(r3)) / (2 * alpha);
        if (r4 * r4 <= 1 - l2) { x0 = 1 - 2 * l2; break; }
      }
      double ct = 2 * unif(r) - 1, ph = 2 * M_PI * unif(r), st = sqrt(1 - ct * ct), ra = sqrt(fmax(0, 1 - x0 * x0));
      double q1 = ra * st * cos(ph), q2 = ra * st * sin(ph), q3 = ra * ct;
      x00 = x0 + I * q3; x01 = q2 + I * q1; x10 = -q2 + I * q1; x11 = x0 - I * q3;
    }
    cplx r00 = x00 * vd00 + x01 * vd10, r01 = x00 * vd01 + x01 * vd11;
    cplx r10 = x10 * vd00 + x11 * vd10, r11 = x10 * vd01 + x11 * vd11;
    rot_rows(u, i, j, r00, r01, r10, r11);
  }
}

static int *par[2], npar[2];
static uint64_t (*rng)[4];

static void sweep(lat *a, double beta, int over) {
  for (int mu = 0; mu < 4; mu++)
    for (int p = 0; p < 2; p++) {
#pragma omp parallel for schedule(static)
      for (int n = 0; n < npar[p]; n++) {
        int s = par[p][n];
        su3 A = staple(a, s, mu);
        update_link(&a->U[s * 4 + mu], &A, beta, rng[s], over);
      }
    }
#pragma omp parallel for schedule(static)
  for (int l = 0; l < 4 * a->V; l++) reunit(&a->U[l]);
}

static void block(const lat *a, lat *b, double c) {
  int Lb = b->L, La = a->L;
#pragma omp parallel for schedule(static)
  for (int y = 0; y < b->V; y++) {
    int cy[4] = {y % Lb, (y / Lb) % Lb, (y / (Lb * Lb)) % Lb, y / (Lb * Lb * Lb)};
    int x = 2 * cy[0] + La * (2 * cy[1] + La * (2 * cy[2] + La * 2 * cy[3]));
    for (int mu = 0; mu < 4; mu++) {
      int m = mu + 1, straight[2] = {m, m};
      su3 X = path(a, x, straight, 2);
      for (int nu = 0; nu < 4; nu++) {
        if (nu == mu) continue;
        for (int sg = -1; sg <= 1; sg += 2) {
          int v = sg * (nu + 1), p[4] = {v, m, m, -v};
          su3 S = path(a, x, p, 4);
          for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++) X.e[i][j] += c * S.e[i][j];
        }
      }
      b->U[y * 4 + mu] = proj_su3(X);
    }
  }
}

/* G(X,Y) = sum_a Im tr(l_a X) Im tr(l_a Y) */
static inline double Gf(const su3 *X, const su3 *Y) {
  su3 xyd = muld(X, Y), xy = mul(X, Y);
  cplx tx = tr(X), ty = tr(Y);
  return creal(tr(&xyd) - tx * conj(ty) / 3.0) - creal(tr(&xy) - tx * ty / 3.0);
}

static void measure(const lat *a, double *Lk, double *G, double *plaq) {
  double l[NT] = {0}, g[NT * NT] = {0}, pl = 0;
#pragma omp parallel for reduction(+ : l[:NT], g[:NT * NT], pl) schedule(static)
  for (int s = 0; s < a->V; s++)
    for (int mu = 0; mu < 4; mu++) {
      su3 X[NT];
      for (int t = 0; t < NT; t++) {
        su3 A = staple_sum(a, s, mu, t);
        X[t] = mul(&a->U[s * 4 + mu], &A);
      }
      for (int k = 0; k < NT; k++) {
        l[k] += creal(tr(&X[k]));
        for (int i = 0; i < NT; i++) g[k * NT + i] += Gf(&X[k], &X[i]);
      }
      pl += creal(tr(&X[0]));
    }
  double nl = 4.0 * a->V;
  for (int k = 0; k < NT; k++) {
    Lk[k] = l[k] / nl;
    for (int i = 0; i < NT; i++) G[k * NT + i] = g[k * NT + i] / nl;
  }
  *plaq = pl / nl / (3.0 * 6.0); /* each link is in 6 plaquettes */
}

int main(int argc, char **argv) {
  if (argc < 8) {
    fprintf(stderr, "usage: %s L beta nlev ntherm nmeas nsep seed [c1,c2,...] [n0]\n", argv[0]);
    return 1;
  }
  int L = atoi(argv[1]);
  double beta = atof(argv[2]);
  int nlev = atoi(argv[3]), ntherm = atoi(argv[4]), nmeas = atoi(argv[5]), nsep = atoi(argv[6]);
  uint64_t seed = strtoull(argv[7], 0, 10);
  double cs[8];
  int nc = 0;
  {
    static char buf[256];
    strncpy(buf, argc > 8 ? argv[8] : "0.5", 255);
    for (char *t = strtok(buf, ","); t && nc < 8; t = strtok(0, ",")) cs[nc++] = atof(t);
  }
  int n0 = argc > 9 ? atoi(argv[9]) : 20;
  const int nor = 4;
  if (L >> nlev << nlev != L || (L >> nlev) < 2) { fprintf(stderr, "L must be divisible by 2^nlev\n"); return 1; }
  /* lv[0] = fine lattice; lv[1 + ic*nlev + k-1] = level k blocked with c_ic */
  lat *lv = malloc(sizeof(lat) * (nc * nlev + 1));
  lv[0] = make_lat(L);
  for (int ic = 0; ic < nc; ic++)
    for (int k = 1; k <= nlev; k++) lv[1 + ic * nlev + k - 1] = make_lat(L >> k);
  lat *a = &lv[0];
  par[0] = malloc(sizeof(int) * a->V); par[1] = malloc(sizeof(int) * a->V); npar[0] = npar[1] = 0;
  for (int s = 0; s < a->V; s++) {
    int c4 = s % L + (s / L) % L + (s / (L * L)) % L + s / (L * L * L);
    par[c4 & 1][npar[c4 & 1]++] = s;
  }
  rng = malloc(sizeof(uint64_t[4]) * a->V);
  for (int s = 0; s < a->V; s++) {
    uint64_t x = seed * 0x100000001b3ULL + (uint64_t)s;
    for (int k = 0; k < 4; k++) rng[s][k] = splitmix(&x);
  }
  for (int l = 0; l < 4 * a->V; l++) a->U[l] = ident();
  printf("# su3_mcrg L=%d beta=%.4f nlev=%d ntherm=%d nmeas=%d nsep=%d seed=%llu n0=%d threads=%d c=", L, beta,
         nlev, ntherm, nmeas, nsep, (unsigned long long)seed, n0, omp_get_max_threads());
  for (int ic = 0; ic < nc; ic++) printf("%s%.3f", ic ? "," : "", cs[ic]);
  printf("\n# S meas ic lev plaq L0 L1 L2 G00 G01 G02 G10 G11 G12 G20 G21 G22\n");
  double t0 = omp_get_wtime();
  for (int n = 0; n < ntherm; n++) {
    sweep(a, beta, 0);
    for (int o = 0; o < nor; o++) sweep(a, beta, 1);
  }
  fprintf(stderr, "therm done %.1fs\n", omp_get_wtime() - t0);
  for (int m = 0; m < nmeas; m++) {
    for (int n = 0; n < nsep; n++) {
      sweep(a, beta, 0);
      for (int o = 0; o < nor; o++) sweep(a, beta, 1);
    }
    for (int ic = 0; ic < nc; ic++) {
      for (int k = 1; k <= nlev; k++)
        block(k == 1 ? &lv[0] : &lv[1 + ic * nlev + k - 2], &lv[1 + ic * nlev + k - 1], cs[ic]);
      for (int k = (m < n0 && ic == 0 ? 0 : 1); k <= nlev; k++) {
        double Lk[NT], G[NT * NT], pl;
        measure(k ? &lv[1 + ic * nlev + k - 1] : &lv[0], Lk, G, &pl);
        printf("S %d %d %d %.10f", m, ic, k, pl);
        for (int q = 0; q < NT; q++) printf(" %.10e", Lk[q]);
        for (int q = 0; q < NT * NT; q++) printf(" %.10e", G[q]);
        printf("\n");
      }
    }
    fflush(stdout);
    if (m % 10 == 0) fprintf(stderr, "meas %d/%d %.1fs\n", m + 1, nmeas, omp_get_wtime() - t0);
  }
  return 0;
}
