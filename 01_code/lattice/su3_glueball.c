/* su3_glueball.c -- SU(3) Wilson-action lattice Monte Carlo for the DT-YM paper.
 *
 * Measures, on an L^3 x T periodic lattice at coupling beta (S = beta sum (1 - Re tr U_p / 3)):
 *   - the average plaquette,
 *   - 0++ glueball correlators of spatial plaquettes built from APE-smeared spatial links
 *     at four smearing levels (for a variational analysis),
 *   - on-axis Wilson loops W(r,t) with smeared spatial links (for the string tension).
 * Update: Cabibbo-Marinari heat-bath (Kennedy-Pendleton SU(2) subgroups) + over-relaxation.
 * Each site has its own xoshiro256** stream, so results do not depend on the thread count.
 *
 * Output (text, one block per bin of `binsize` measurements):
 *   B bin plaq
 *   M k <O_k>                      (k = smearing level, O = per-slice mean of Re tr P / 3)
 *   C k l t <O_k(t0) O_l(t0+t)>    (t = 0..T/2, averaged over t0)
 *   W r t <W(r,t)>                 (r = 1..L/2, t = 1..T/2)
 *
 * Build: gcc -O3 -march=native -fopenmp -o su3_glueball su3_glueball.c -lm
 * Run:   ./su3_glueball L T beta ntherm nbins binsize seed [wlevel] > out.txt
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

#define NLEV 4
static const int levels[NLEV] = {2, 6, 12, 24}; /* cumulative APE iterations */
static const double ape_alpha = 0.5;

static int L, T, V, L3;
static int (*up)[4], (*dn)[4];
static su3 *U, *Us, *Un;
static uint64_t (*rng)[4];
static int *par[2], npar[2];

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
static inline su3 dag(const su3 *a) {
  su3 c;
  for (int i = 0; i < 3; i++)
    for (int j = 0; j < 3; j++) c.e[i][j] = conj(a->e[j][i]);
  return c;
}
static inline void acc(su3 *a, const su3 *b) {
  for (int i = 0; i < 3; i++)
    for (int j = 0; j < 3; j++) a->e[i][j] += b->e[i][j];
}
static inline double retr(const su3 *a) { return creal(a->e[0][0] + a->e[1][1] + a->e[2][2]); }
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
/* gauge-covariant projection onto SU(3): unitary polar factor (scaled Newton), then det phase */
static su3 proj_su3(su3 y) {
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

/* ---------- lattice ---------- */
static int coord(int s, int mu) {
  int c[4];
  c[0] = s % L; s /= L; c[1] = s % L; s /= L; c[2] = s % L; c[3] = s / L;
  return c[mu];
}
static int shift(int s, int mu, int n) {
  for (int k = 0; k < n; k++) s = up[s][mu];
  return s;
}
static void geometry(void) {
  V = L * L * L * T; L3 = L * L * L;
  up = malloc(sizeof(int[4]) * V); dn = malloc(sizeof(int[4]) * V);
  par[0] = malloc(sizeof(int) * V); par[1] = malloc(sizeof(int) * V); npar[0] = npar[1] = 0;
  for (int s = 0; s < V; s++) {
    int c[4] = {s % L, (s / L) % L, (s / (L * L)) % L, s / L3}, n[4] = {L, L, L, T};
    for (int mu = 0; mu < 4; mu++) {
      int cu[4], cd[4];
      memcpy(cu, c, sizeof c); memcpy(cd, c, sizeof c);
      cu[mu] = (c[mu] + 1) % n[mu]; cd[mu] = (c[mu] + n[mu] - 1) % n[mu];
      up[s][mu] = cu[0] + L * (cu[1] + L * (cu[2] + L * cu[3]));
      dn[s][mu] = cd[0] + L * (cd[1] + L * (cd[2] + L * cd[3]));
    }
    int p = (c[0] + c[1] + c[2] + c[3]) & 1;
    par[p][npar[p]++] = s;
  }
}

/* sum of staples A with link(s,mu) * A closing each plaquette; field f with nd dirs/site */
static su3 staple(const su3 *f, int nd, int s, int mu, int nnu) {
  su3 A = zero();
  for (int nu = 0; nu < nnu; nu++) {
    if (nu == mu) continue;
    int sp = up[s][mu], sn = up[s][nu], sd = dn[s][nu], spd = dn[sp][nu];
    su3 t1 = muld(&f[sp * nd + nu], &f[sn * nd + mu]);
    su3 t2 = muld(&t1, &f[s * nd + nu]);
    acc(&A, &t2);
    su3 b1 = mul(&f[sd * nd + mu], &f[spd * nd + nu]);
    su3 b2 = dmul(&b1, &f[sd * nd + nu]);
    acc(&A, &b2);
  }
  return A;
}

/* apply 2x2 matrix R (r00 r01; r10 r11) on rows i,j of u */
static inline void rot_rows(su3 *u, int i, int j, cplx r00, cplx r01, cplx r10, cplx r11) {
  for (int k = 0; k < 3; k++) {
    cplx a = u->e[i][k], b = u->e[j][k];
    u->e[i][k] = r00 * a + r01 * b;
    u->e[j][k] = r10 * a + r11 * b;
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
    /* V = (a0 + i a3, a2 + i a1; -a2 + i a1, a0 - i a3); Vd = V^dag */
    cplx vd00 = a0 - I * a3, vd01 = -a2 - I * a1, vd10 = a2 - I * a1, vd11 = a0 + I * a3;
    cplx x00, x01, x10, x11;
    if (over) { /* R = Vd Vd */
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

static void sweep(double beta, int over) {
  for (int mu = 0; mu < 4; mu++)
    for (int p = 0; p < 2; p++) {
#pragma omp parallel for schedule(static)
      for (int n = 0; n < npar[p]; n++) {
        int s = par[p][n];
        su3 A = staple(U, 4, s, mu, 4);
        update_link(&U[s * 4 + mu], &A, beta, rng[s], over);
      }
    }
#pragma omp parallel for schedule(static)
  for (int l = 0; l < 4 * V; l++) reunit(&U[l]);
}

static double plaquette(void) {
  double sum = 0;
#pragma omp parallel for reduction(+ : sum) schedule(static)
  for (int s = 0; s < V; s++)
    for (int mu = 0; mu < 4; mu++)
      for (int nu = mu + 1; nu < 4; nu++) {
        su3 t1 = mul(&U[s * 4 + mu], &U[up[s][mu] * 4 + nu]);
        su3 t2 = muld(&t1, &U[up[s][nu] * 4 + mu]);
        su3 t3 = muld(&t2, &U[s * 4 + nu]);
        sum += retr(&t3);
      }
  return sum / (3.0 * 6.0 * V);
}

static void ape_step(void) {
#pragma omp parallel for schedule(static)
  for (int s = 0; s < V; s++)
    for (int i = 0; i < 3; i++) {
      su3 A = staple(Us, 3, s, i, 3), S = dag(&A), X;
      for (int a = 0; a < 3; a++)
        for (int b = 0; b < 3; b++) X.e[a][b] = (1 - ape_alpha) * Us[s * 3 + i].e[a][b] + ape_alpha / 4.0 * S.e[a][b];
      Un[s * 3 + i] = proj_su3(X);
    }
  su3 *t = Us; Us = Un; Un = t;
}

static void slice_ops(double *O) { /* O[t] = per-slice mean of Re tr P_ij / 3 over spatial plaquettes */
  for (int t = 0; t < T; t++) O[t] = 0;
#pragma omp parallel
  {
    double loc[T];
    for (int t = 0; t < T; t++) loc[t] = 0;
#pragma omp for schedule(static)
    for (int s = 0; s < V; s++)
      for (int i = 0; i < 3; i++)
        for (int j = i + 1; j < 3; j++) {
          su3 t1 = mul(&Us[s * 3 + i], &Us[up[s][i] * 3 + j]);
          su3 t2 = muld(&t1, &Us[up[s][j] * 3 + i]);
          su3 t3 = muld(&t2, &Us[s * 3 + j]);
          loc[s / L3] += retr(&t3);
        }
#pragma omp critical
    for (int t = 0; t < T; t++) O[t] += loc[t];
  }
  for (int t = 0; t < T; t++) O[t] /= 9.0 * L3;
}

static void wilson_loops(double *w, int rmax, int tmax) { /* w[(r-1)*tmax + t-1] */
  su3 *Tl = malloc(sizeof(su3) * (size_t)V * tmax), *Sl = malloc(sizeof(su3) * V);
  int *pos = malloc(sizeof(int) * V);
#pragma omp parallel for schedule(static)
  for (int s = 0; s < V; s++) {
    su3 cur = U[s * 4 + 3];
    int p = up[s][3];
    Tl[s] = cur;
    for (int t = 2; t <= tmax; t++) {
      cur = mul(&cur, &U[p * 4 + 3]);
      p = up[p][3];
      Tl[(size_t)(t - 1) * V + s] = cur;
    }
  }
  int n = rmax * tmax;
  for (int k = 0; k < n; k++) w[k] = 0;
  for (int i = 0; i < 3; i++) {
    for (int s = 0; s < V; s++) { Sl[s] = ident(); pos[s] = s; }
    for (int r = 1; r <= rmax; r++) {
#pragma omp parallel for schedule(static)
      for (int s = 0; s < V; s++) { Sl[s] = mul(&Sl[s], &Us[pos[s] * 3 + i]); pos[s] = up[pos[s]][i]; }
      double acc_t[64] = {0};
#pragma omp parallel for reduction(+ : acc_t[:64]) schedule(static)
      for (int s = 0; s < V; s++) {
        int st = s;
        for (int t = 1; t <= tmax; t++) {
          st = up[st][3];
          su3 a = mul(&Sl[s], &Tl[(size_t)(t - 1) * V + pos[s]]);
          su3 b = muld(&a, &Sl[st]);
          su3 c = muld(&b, &Tl[(size_t)(t - 1) * V + s]);
          acc_t[t - 1] += retr(&c);
        }
      }
      for (int t = 1; t <= tmax; t++) w[(r - 1) * tmax + t - 1] += acc_t[t - 1] / (3.0 * 3.0 * V);
    }
  }
  free(Tl); free(Sl); free(pos);
}

int main(int argc, char **argv) {
  if (argc < 8) {
    fprintf(stderr, "usage: %s L T beta ntherm nbins binsize seed [wlevel]\n", argv[0]);
    return 1;
  }
  L = atoi(argv[1]); T = atoi(argv[2]);
  double beta = atof(argv[3]);
  int ntherm = atoi(argv[4]), nbins = atoi(argv[5]), binsize = atoi(argv[6]);
  uint64_t seed = strtoull(argv[7], 0, 10);
  int wlevel = argc > 8 ? atoi(argv[8]) : 2;
  const int nor = 4, wevery = 10;
  geometry();
  U = malloc(sizeof(su3) * 4 * V); Us = malloc(sizeof(su3) * 3 * V); Un = malloc(sizeof(su3) * 3 * V);
  rng = malloc(sizeof(uint64_t[4]) * V);
  for (int s = 0; s < V; s++) {
    uint64_t x = seed * 0x100000001b3ULL + (uint64_t)s;
    for (int k = 0; k < 4; k++) rng[s][k] = splitmix(&x);
  }
  for (int l = 0; l < 4 * V; l++) U[l] = ident();
  int tc = T / 2, rmax = L / 2, tmax = T / 2;
  if (tmax > 64) tmax = 64;
  printf("# su3_glueball L=%d T=%d beta=%.4f ntherm=%d nbins=%d binsize=%d seed=%llu wlevel=%d threads=%d\n", L, T,
         beta, ntherm, nbins, binsize, (unsigned long long)seed, levels[wlevel], omp_get_max_threads());
  printf("# levels");
  for (int k = 0; k < NLEV; k++) printf(" %d", levels[k]);
  printf(" ape_alpha=%.3f nor=%d wevery=%d\n", ape_alpha, nor, wevery);
  double t0 = omp_get_wtime();
  for (int n = 0; n < ntherm; n++) {
    sweep(beta, 0);
    for (int o = 0; o < nor; o++) sweep(beta, 1);
    if (n % 100 == 0) fprintf(stderr, "therm %d plaq %.6f\n", n, plaquette());
  }
  fprintf(stderr, "therm done %.1fs\n", omp_get_wtime() - t0);
  double *O = malloc(sizeof(double) * NLEV * T), *w = malloc(sizeof(double) * rmax * tmax);
  double *Cb = malloc(sizeof(double) * NLEV * NLEV * (tc + 1)), *Wb = malloc(sizeof(double) * rmax * tmax);
  for (int b = 0; b < nbins; b++) {
    double pl = 0, Mb[NLEV] = {0};
    int nw = 0;
    memset(Cb, 0, sizeof(double) * NLEV * NLEV * (tc + 1));
    memset(Wb, 0, sizeof(double) * rmax * tmax);
    for (int m = 0; m < binsize; m++) {
      sweep(beta, 0);
      for (int o = 0; o < nor; o++) sweep(beta, 1);
      pl += plaquette();
      for (int s = 0; s < V; s++)
        for (int i = 0; i < 3; i++) Us[s * 3 + i] = U[s * 4 + i];
      int done = 0;
      for (int k = 0; k < NLEV; k++) {
        while (done < levels[k]) { ape_step(); done++; }
        slice_ops(O + k * T);
        if (k == wlevel && m % wevery == 0) {
          wilson_loops(w, rmax, tmax);
          for (int q = 0; q < rmax * tmax; q++) Wb[q] += w[q];
          nw++;
        }
      }
      for (int k = 0; k < NLEV; k++) {
        for (int t = 0; t < T; t++) Mb[k] += O[k * T + t] / T;
        for (int l = 0; l < NLEV; l++)
          for (int t = 0; t <= tc; t++) {
            double c = 0;
            for (int s0 = 0; s0 < T; s0++) c += O[k * T + s0] * O[l * T + (s0 + t) % T];
            Cb[(k * NLEV + l) * (tc + 1) + t] += c / T;
          }
      }
    }
    printf("B %d %.10f\n", b, pl / binsize);
    for (int k = 0; k < NLEV; k++) printf("M %d %.12e\n", k, Mb[k] / binsize);
    for (int k = 0; k < NLEV; k++)
      for (int l = 0; l < NLEV; l++)
        for (int t = 0; t <= tc; t++) printf("C %d %d %d %.12e\n", k, l, t, Cb[(k * NLEV + l) * (tc + 1) + t] / binsize);
    if (nw)
      for (int r = 1; r <= rmax; r++)
        for (int t = 1; t <= tmax; t++) printf("W %d %d %.12e\n", r, t, Wb[(r - 1) * tmax + t - 1] / nw);
    fflush(stdout);
    fprintf(stderr, "bin %d/%d plaq %.6f  %.1fs\n", b + 1, nbins, pl / binsize, omp_get_wtime() - t0);
  }
  return 0;
}
