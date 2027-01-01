// Geometry of the shell: solution data, boundary functions from the two embeddings, Einstein tensor of the body, both surface layers.
// Coordinates of the body: t=tau, l=ln|x|, and on the sphere of directions chart 0: (phi,mu), mu=cos theta in [0,3/4]; chart 1: (eta,xi)=sin theta (sin phi,cos phi)
// at eta=0, xi=sin theta in [0,3/4].  c=cos^2 theta, sigma=|x|^2, om=sin^2 theta dphi.  With the components A,Bm,Bp,C,D,E',F,G,Hm,Hp of CONDITIONS.md, Section 1
//   g = A dt^2 + 2b dt dl - Bm dt dc + 2C dt om + gl dl^2 + 2P dl dc + 2Q dl om + D(dtheta^2+sin^2 theta dphi^2) + (E'-D)(d cos theta)^2 - Hm dc om,
//   b=(Bp+(1-2c)Bm)/2, Q=(Hp+(1-2c)Hm)/2, P=(E'-D+sigma(G-F))/2, gl=c(E'-D)+sigma((1-2c)F+2cG)      (derived by hand from the definition; symcheck.py proves it)
#pragma once
#include "ball.h"
#ifndef ORDER
#define ORDER 4
#endif
#ifndef KORD
#define KORD 7
#endif
typedef TM<3, ORDER> T3;
typedef TM<2, ORDER> S3;
typedef T2<KORD> T2K;
struct P3 {
  int n[3];
  std::vector<B> c;
};
struct Side {
  B a, M;
  P3 emb[4], nuS, omS, val[10], du[10];
}; // 0: outer (extremal Kerr), 1: inner (Schwarzschild of mass m); val, du: comp and d_u comp at the surface
struct Sol {
  B rb;
  P3 comp[10], nu, om;
  Side S[2];
  double taub = 0;
  B vs, ra, rc, vc, v1; // taub,...: constants chosen by hand, see CONDITIONS.md, Section 3
  static double num(FILE *f) {
    char s[64];
    REQUIRE(std::fscanf(f, "%63s", s) == 1);
    char *e;
    double x = std::strtod(s, &e);
    REQUIRE(*e == 0 && std::isfinite(x));
    return x;
  }
  static B bl(FILE *f) {
    double m = num(f), r = num(f);
    return B(m, r);
  }
  static P3 poly(FILE *f, const char *name) {
    char s[64];
    P3 p;
    REQUIRE(std::fscanf(f, "%63s %d %d %d", s, p.n, p.n + 1, p.n + 2) == 4 && !std::strcmp(s, name));
    int N = p.n[0] * p.n[1] * p.n[2];
    REQUIRE(N > 0 && p.n[0] <= 20 && p.n[1] <= 12 && p.n[2] <= 24);
    for (int i = 0; i < N; i++) p.c.push_back(bl(f));
    return p;
  }
  void load(const char *fn) {
    FILE *f = std::fopen(fn, "r");
    REQUIRE(f);
    char s[32];
    REQUIRE(std::fscanf(f, "%31s", s) == 1 && !std::strcmp(s, "center") && num(f) == 0.5);
    rb = bl(f);
    REQUIRE(rb.lo() > 0.01 && rb.hi() < 0.99);
    for (int i = 0; i < 10; i++) {
      std::snprintf(s, 32, "comp%d", i);
      comp[i] = poly(f, s);
    }
    nu = poly(f, "nu");
    om = poly(f, "om");
    for (int i = 0; i < 2; i++) {
      Side &q = S[i];
      q.a = bl(f);
      q.M = bl(f);
      for (int k = 0; k < 4; k++) {
        std::snprintf(s, 32, "emb%d%d", i, k);
        q.emb[k] = poly(f, s);
      }
      std::snprintf(s, 32, "nuS%d", i);
      q.nuS = poly(f, s);
      std::snprintf(s, 32, "omS%d", i);
      q.omS = poly(f, s);
      for (int k = 0; k < 10; k++) {
        std::snprintf(s, 32, "val%d%d", i, k);
        q.val[k] = poly(f, s);
        std::snprintf(s, 32, "du%d%d", i, k);
        q.du[k] = poly(f, s);
      }
    }
    taub = num(f);
    vs = bl(f);
    ra = bl(f);
    rc = bl(f);
    vc = bl(f);
    v1 = bl(f);
    std::fclose(f);
  }
};
static const int TB[10] = {0, 1,  -1, 2, 3,
                           4, -1, -1, 5, -1}; // number of the boundary function (A,BB,C,D,EE,LL of base1) of a tangential component, -1: free component
static double BIN[24][24];
static struct BinInit {
  BinInit() {
    for (int i = 0; i < 24; i++)
      for (int j = 0; j < 24; j++) BIN[i][j] = j == 0 ? 1 : (i == 0 ? 0 : BIN[i - 1][j - 1] + BIN[i - 1][j]);
  }
} binInit;
// polynomial re-expanded about a centre (three variables t,s,q), coefficients are balls
// The data are coefficients in the powers of (t-CEN,u-CEN,q-CEN) (export.py writes them so, exactly): about 0 the coefficients of a polynomial of degree 12 are up to 2^12 times larger and cancel near t=1.
static const double CEN = 0.5;
static inline B cen(const B &x) {
  double d = x.m - CEN, bb = d - x.m, e = (x.m - (d - bb)) + (-CEN - bb);
  B o;
  o.m = d;
  o.r = e == 0 ? x.r : (x.r + ab(e)) * G + TINY;
  return o;
} // e: exact error of the subtraction (two-sum), 0 for the dyadic centres of the boxes
struct Loc {
  int n0, n1, n2;
  double m[1024], r[1024];
  void set(const P3 &p, const B c[3]) {
    settq(p, c);
    shs(c[1]);
  }
  void settq(const P3 &p, const B c[3]) {
    n0 = p.n[0];
    n1 = p.n[1];
    n2 = p.n[2];
    int N = n0 * n1 * n2;
    REQUIRE(N <= 1024);
    for (int i = 0; i < N; i++) {
      m[i] = p.c[i].m;
      r[i] = p.c[i].r;
    }
    shift(n0, n1 * n2, 1, N, cen(c[0]));
    shift(n2, 1, n0 * n1, n2, cen(c[2]));
  }
  void shs(const B &x) { shift(n1, n2, n0, n1 * n2, cen(x)); }
  void copy(const Loc &o) {
    n0 = o.n0;
    n1 = o.n1;
    n2 = o.n2;
    int N = n0 * n1 * n2;
    std::memcpy(m, o.m, N * 8);
    std::memcpy(r, o.r, N * 8);
  }
  void shift(int n, int st, int cnt, int blk, const B &x) {
    double X = x.m, XR = x.r, AX = ab(X) + XR;
    if (X == 0 && XR == 0) return; // Horner scheme
    for (int o = 0; o < cnt; o++)
      for (int i = 0; i < n - 1; i++)
        for (int l = n - 2; l >= i; l--) {
          double *M = m + o * blk + l * st, *R = r + o * blk + l * st;
          const double *M1 = M + st, *R1 = R + st;
          for (int q = 0; q < st; q++) {
            double t = X * M1[q], s = M[q] + t;
            R[q] = (R[q] + AX * R1[q] + XR * ab(M1[q]) + E8 * (ab(t) + ab(s))) * G + TINY;
            M[q] = s;
          }
        }
  }
  B at(int i, int j, int k) const {
    if (i >= n0 || j >= n1 || k >= n2) return B(0.0);
    int q = (i * n1 + j) * n2 + k;
    B o;
    o.m = m[q];
    o.r = r[q];
    return o;
  }
};
// range of the Taylor coefficients of p in (t,q) (n1=1) at the points of the box centre+-(h0,h2)
static B rangecoef(const Loc &L, int i, int k, double h0, double h2) {
  B o = L.at(i, 0, k);
  double e = 0;
  for (int l = i; l < L.n0; l++)
    for (int n = k; n < L.n2; n++) {
      if (l == i && n == k) continue;
      double f = BIN[l][i] * BIN[n][k];
      for (int a = i; a < l; a++) f *= h0 * G;
      for (int a = k; a < n; a++) f *= h2 * G;
      if (f == 0) continue;
      int q = l * L.n2 + n;
      e = (e + f * (ab(L.m[q]) + L.r[q])) * G;
    }
  if (e > 0) o.r = (o.r + e) * G + TINY;
  return o;
}
// powers of the increment d = al u + be u^2 of c=p^2 (sg=1), c=1-p^2 (sg=-1) or of the variable itself (sg=0: d=h u), |u|<=1, truncated at degree ORDER
struct Pow {
  double w, c[24][ORDER + 1], tot[24], tail[24]; // d^b = sum_k c[b][k] u^k + tail ; tot[b]>=|d|^b
  Pow(double x, double h, double sg) {
    double al = sg == 0 ? h : sg * 2 * x * h, be = sg == 0 ? 0 : sg * h * h;
    w = (ab(al) + ab(be)) * G;
    double f[17] = {1};
    int dg = 0;
    tot[0] = 1;
    for (int b = 0; b < 24; b++) {
      double t = 0;
      for (int k = 0; k <= ORDER; k++) c[b][k] = k <= dg && k < 17 ? f[k] : 0;
      for (int k = ORDER + 1; k <= std::min(dg, 16); k++) t += ab(f[k]);
      if (dg > 16) t = tot[b];
      tail[b] = t * G;
      if (b == 23) break;
      tot[b + 1] = tot[b] * w * G;
      if (b < 8) {
        double g[17] = {0};
        for (int k = 0; k <= dg && k < 17; k++) {
          if (k + 1 < 17) g[k + 1] += al * f[k];
          if (k + 2 < 17) g[k + 2] += be * f[k];
        }
        std::memcpy(f, g, sizeof f);
        dg += 2;
      } else {
        std::memset(f, 0, sizeof f);
        dg = 99;
      }
    }
  }
};
// Taylor coefficient (i,j,k) of the local polynomial as a function on the box, as Taylor model.  VS,VQ: index of the box variable of s and q.
// First the sums over the power a of dt (|dt|<=ht) for fixed i: U[a] = coefficient of (dt/ht)^a, Sf[a] = sum_{b>=a}|U[b]| + radii, Ab = sum of moduli.
template <class T> struct Conv {
  static constexpr int P = T::P;
  int n1, n2, i;
  bool zero;
  double U[P + 1][256], Sf[P + 2][256], Ab[256];
  Conv(const Loc &L, int i_, double ht) : n1(L.n1), n2(L.n2), i(i_), zero(i_ >= L.n0) {
    if (zero) return;
    int N = n1 * n2;
    REQUIRE(N <= 256);
    for (int q = 0; q < N; q++) {
      Ab[q] = 0;
      for (int a = 0; a <= P; a++) U[a][q] = 0;
      Sf[P + 1][q] = 0;
    }
    double hp = 1;
    for (int l = i; l < L.n0; l++) {
      int a = l - i;
      double f = BIN[l][i] * hp;
      const double *M = L.m + l * N, *R = L.r + l * N;
      for (int q = 0; q < N; q++) {
        double c = M[q] * f, ac = ab(c);
        Ab[q] += ac;
        Sf[P + 1][q] += R[q] * f;
        if (a <= P) U[a][q] = c;
        else Sf[P + 1][q] += ac;
      }
      hp *= ht;
      if (ht == 0) break;
    }
    for (int a = P; a >= 0; a--)
      for (int q = 0; q < N; q++) Sf[a][q] = Sf[a + 1][q] + ab(U[a][q]);
  }
  T get(int j, int k, const Pow *S, const Pow &Q, int VS, int VQ) const {
    T o(0.0);
    if (zero || j >= n1 || k >= n2) return o;
    double R = 0, A = 0;
    for (int m = j; m < n1; m++) {
      int b = m - j;
      double fs = BIN[m][j], ws = fs * (S ? S->tot[b] : 1);
      for (int n = k; n < n2; n++) {
        int g = n - k, q = m * n2 + n;
        double fq = BIN[n][k], w = ws * fq * Q.tot[g];
        int a0 = std::max(0, P + 1 - b - g);
        R += w * Sf[a0][q];
        A += w * Ab[q];
        if (b + g > P) continue;
        for (int d1 = b; d1 <= std::min(2 * b, P); d1++) {
          double cs = S ? S->c[b][d1] : 1;
          for (int d2 = g; d2 <= std::min(2 * g, P); d2++) {
            double cc = fs * fq * cs * Q.c[g][d2];
            for (int a = 0; a < a0; a++) {
              double v = U[a][q] * cc;
              if (a + d1 + d2 <= P) {
                int e[3] = {a, 0, 0};
                if (S) e[VS] = d1;
                e[VQ] = d2;
                o.c[ID.id[e[0]][e[1]][e[2]]] += v;
              } else R += ab(v);
            }
          }
        }
        if ((S && S->tail[b] > 0) || Q.tail[g] > 0)
          for (int a = 0; a < a0; a++) {
            double c = ab(U[a][q]) * fs * fq;
            R += c * ((S ? S->tail[b] * Q.tot[g] : 0) + (S ? S->tot[b] : 1) * Q.tail[g]);
          }
      }
    }
    o.r = (R + 2 * E32 * A) * (1 + 0x1p-40) + TINY;
    o.nz = true;
    return o;
  } // at most 2^11 terms
  struct Id {
    int id[P + 1][P + 1][P + 1];
    Id() {
      for (int a = 0; a <= P; a++)
        for (int b = 0; b <= P; b++)
          for (int c = 0; c <= P; c++) id[a][b][c] = T::I.find(a, b, c);
    }
  };
  static inline const Id ID{};
};
template <class T> static T conv2(const T2K &L, int i, int k, double ht, const Pow &Q, int VQ) {
  constexpr int P = T::P;
  T o(0.0);
  double hp = 1, R = 0, A = 0;
  for (int l = i; l <= KORD; l++) {
    int a = l - i;
    double f0 = BIN[l][i] * hp;
    for (int n = k; l + n <= KORD; n++) {
      int g = n - k;
      int q = t2id(l, n);
      double f = f0 * BIN[n][k], c = L.m[q] * f, full = f * Q.tot[g], mg = ab(L.m[q]) * full;
      A += mg;
      R += L.r[q] * full;
      if (a + g > P) {
        R += mg;
        continue;
      }
      for (int d2 = g; d2 <= 2 * g && d2 <= P; d2++) {
        double v = c * Q.c[g][d2];
        if (a + d2 <= P) {
          int e[3] = {a, 0, 0};
          e[VQ] = d2;
          o.c[Conv<T>::ID.id[e[0]][e[1]][e[2]]] += v;
        } else R += ab(v);
      }
      if (Q.tail[g] > 0) R += ab(c) * Q.tail[g];
    }
    hp *= ht;
    if (ht == 0) break;
  }
  o.r = (R + 2 * E32 * A) * (1 + 0x1p-40) + TINY;
  o.nz = true;
  return o;
}
// base functions of the boundary data.  e[f][i][j] : Taylor coefficients of R,V,m,Phi in (t,q).  out: A,BB,C,D,EE,LL
typedef B Emb[4][KORD + 2][KORD + 2];
static T2K part(const B e[KORD + 2][KORD + 2], int dt, int dq) {
  T2K o;
  for (int i = 0; i <= KORD; i++)
    for (int j = 0; i + j <= KORD; j++) {
      B x = e[i + dt][j + dq];
      if (dt) x = B(double(i + 1)) * x;
      if (dq) x = B(double(j + 1)) * x;
      o.set(t2id(i, j), x);
    }
  return o;
}
static void base1(const Emb e, const B &q, const B &a, const B &Mk, T2K out[6]) {
  T2K R = part(e[0], 0, 0), Rt = part(e[0], 1, 0), Rq = part(e[0], 0, 1), Vt = part(e[1], 1, 0), Vq = part(e[1], 0, 1), m = part(e[2], 0, 0),
      mt = part(e[2], 1, 0), mq = part(e[2], 0, 1), Ft = part(e[3], 1, 0), Fq = part(e[3], 0, 1), Q(0.0);
  Q.set(0, q);
  Q.set(t2id(0, 1), B(1.0));
  T2K S2 = 1.0 - Q;
  B a2 = a * a;
  T2K QS = Q * S2, mm = m * m, Y = 1.0 - 2.0 * (Q * m) - QS * mm, Z = 1.0 + S2 * m - 2.0 * (Q * m) + 2.0 * (QS * mq), ze = m + 2.0 * (Q * mq) + Q * mm;
  T2K s2Y = S2 * Y, R2 = a2 + R * R, Sg = R2 - a2 * s2Y, iS = inv(Sg), iY = inv(Y), w = (2.0 * Mk) * (R * iS), Bb = R2 + a2 * (w * s2Y);
  T2K gvv = w - 1.0, k1 = (-a) * (w * Y), k2 = (-a) * Y, k3 = Y * Bb;
  T2K A = gvv * (Vt * Vt) + 2.0 * (Vt * Rt) + S2 * (2.0 * (k1 * (Vt * Ft)) + 2.0 * (k2 * (Rt * Ft)) + k3 * (Ft * Ft) + Sg * Q * (mt * mt) * iY);
  T2K Cc = k1 * Vt + k2 * Rt + k3 * Ft;
  T2K BB = (-2.0) * (gvv * (Vt * Vq) + Vt * Rq + Rt * Vq + S2 * (k1 * (Vt * Fq + Ft * Vq) + k2 * (Rt * Fq + Ft * Rq) + k3 * (Ft * Fq))) - Sg * Z * mt * iY;
  T2K LL = (-2.0) * (k1 * Vq + k2 * Rq + k3 * Fq);
  T2K brk = 4.0 * (gvv * (Vq * Vq) + 2.0 * (Vq * Rq) + S2 * (2.0 * (k1 * (Vq * Fq)) + 2.0 * (k2 * (Rq * Fq)) + k3 * (Fq * Fq)));
  T2K X = R2 * ze * (Z + Y) * iY - a2 * (Z * Z) - a2 * (w * (Y * Y)); // (Sg Z^2/Y - Y Bb)/S2
  out[0] = A;
  out[1] = BB;
  out[2] = Cc;
  out[3] = k3;
  out[4] = k3 + X + Q * brk;
  out[5] = LL;
}
// local expansion of the base functions on the box (t+-ht, q0+-hq): coefficients of order <KORD at the centre, of order KORD enclosed on the whole box (Taylor's formula)
static void baseloc(const Side &s, const B &t, const B &q0, double ht, double hq, Loc L[4], T2K out[6]) {
  B c[3] = {t, B(0.0), q0};
  Emb e;
  for (int f = 0; f < 4; f++) {
    L[f].set(s.emb[f], c);
    for (int i = 0; i < KORD + 2; i++)
      for (int j = 0; j < KORD + 2; j++) e[f][i][j] = L[f].at(i, 0, j);
  }
  base1(e, q0, s.a, s.M, out);
  if (ht == 0 && hq == 0) return;
  for (int f = 0; f < 4; f++)
    for (int i = 0; i < KORD + 2; i++)
      for (int j = 0; j < KORD + 2; j++)
        if (i < L[f].n0 && j < L[f].n2) e[f][i][j] = rangecoef(L[f], i, j, ht, hq);
  T2K b[6];
  B Q = q0;
  Q.r = (Q.r + hq) * G;
  base1(e, Q, s.a, s.M, b);
  for (int f = 0; f < 6; f++)
    for (int j = 0; j <= KORD; j++) {
      int k = t2id(KORD - j, j);
      out[f].set(k, b[f].at(k));
    }
}
// inverse of a symmetric 4x4 matrix, det returned
template <class T> static void inverse4(const T g[4][4], T gi[4][4], T &det) {
  T s0 = g[0][0] * g[1][1] - g[1][0] * g[0][1], s1 = g[0][0] * g[1][2] - g[1][0] * g[0][2], s2 = g[0][0] * g[1][3] - g[1][0] * g[0][3],
    s3 = g[0][1] * g[1][2] - g[1][1] * g[0][2], s4 = g[0][1] * g[1][3] - g[1][1] * g[0][3], s5 = g[0][2] * g[1][3] - g[1][2] * g[0][3];
  T c5 = g[2][2] * g[3][3] - g[3][2] * g[2][3], c4 = g[2][1] * g[3][3] - g[3][1] * g[2][3], c3 = g[2][1] * g[3][2] - g[3][1] * g[2][2],
    c2 = g[2][0] * g[3][3] - g[3][0] * g[2][3], c1 = g[2][0] * g[3][2] - g[3][0] * g[2][2], c0 = g[2][0] * g[3][1] - g[3][0] * g[2][1];
  det = s0 * c5 - s1 * c4 + s2 * c3 + s3 * c2 - s4 * c1 + s5 * c0;
  T id = inv(det), m[4][4];
  m[0][0] = (g[1][1] * c5 - g[1][2] * c4 + g[1][3] * c3) * id;
  m[0][1] = (g[0][2] * c4 - g[0][1] * c5 - g[0][3] * c3) * id;
  m[0][2] = (g[3][1] * s5 - g[3][2] * s4 + g[3][3] * s3) * id;
  m[0][3] = (g[2][2] * s4 - g[2][1] * s5 - g[2][3] * s3) * id;
  m[1][1] = (g[0][0] * c5 - g[0][2] * c2 + g[0][3] * c1) * id;
  m[1][2] = (g[3][2] * s2 - g[3][0] * s5 - g[3][3] * s1) * id;
  m[1][3] = (g[2][0] * s5 - g[2][2] * s2 + g[2][3] * s1) * id;
  m[2][2] = (g[3][0] * s4 - g[3][1] * s2 + g[3][3] * s0) * id;
  m[2][3] = (g[2][1] * s2 - g[2][0] * s4 - g[2][3] * s0) * id;
  m[3][3] = (g[2][0] * s3 - g[2][1] * s1 + g[2][2] * s0) * id;
  for (int i = 0; i < 4; i++)
    for (int j = 0; j < 4; j++) gi[i][j] = (i <= j) ? m[i][j] : m[j][i];
}
// a function of (t,l,c) with first and second derivatives: v,t,l,c,tt,tl,tc,ll,lc,cc
template <class T> struct J3 {
  T d[10];
  J3() {}
  explicit J3(double x) {
    for (int i = 0; i < 10; i++) d[i] = T(0.0);
    d[0] = T(x);
  }
};
#define TJ3 template <class T> static J3<T>
TJ3 operator+(const J3<T> &a, const J3<T> &b) {
  J3<T> r;
  for (int i = 0; i < 10; i++) r.d[i] = a.d[i] + b.d[i];
  return r;
}
TJ3 operator-(const J3<T> &a, const J3<T> &b) {
  J3<T> r;
  for (int i = 0; i < 10; i++) r.d[i] = a.d[i] - b.d[i];
  return r;
}
TJ3 operator*(double k, const J3<T> &b) {
  J3<T> r;
  for (int i = 0; i < 10; i++) r.d[i] = k * b.d[i];
  return r;
}
// product with k(c) resp. with sigma=e^{2l}
TJ3 mulc(const J3<T> &f, const T &k, const T &k1, const T &k2) {
  J3<T> r;
  for (int i = 0; i < 10; i++) r.d[i] = k * f.d[i];
  r.d[3] += k1 * f.d[0];
  r.d[6] += k1 * f.d[1];
  r.d[8] += k1 * f.d[2];
  r.d[9] += 2.0 * (k1 * f.d[3]) + k2 * f.d[0];
  return r;
}
TJ3 muls(const J3<T> &f, const T &s) {
  J3<T> r;
  r.d[0] = s * f.d[0];
  r.d[1] = s * f.d[1];
  r.d[2] = s * (f.d[2] + 2.0 * f.d[0]);
  r.d[3] = s * f.d[3];
  r.d[4] = s * f.d[4];
  r.d[5] = s * (f.d[5] + 2.0 * f.d[1]);
  r.d[6] = s * f.d[6];
  r.d[7] = s * (f.d[7] + 4.0 * f.d[2] + 4.0 * f.d[0]);
  r.d[8] = s * (f.d[8] + 2.0 * f.d[3]);
  r.d[9] = s * f.d[9];
  return r;
}
// function of the four coordinates (t,l,y2,y3) with first and second derivatives, at y2=0 in chart 1, independent of y2 in chart 0
template <class T> struct Jt {
  T v, d[4], h[4][4];
  Jt() : v(0.0) {
    for (int a = 0; a < 4; a++) {
      d[a] = T(0.0);
      for (int b = 0; b < 4; b++) h[a][b] = T(0.0);
    }
  }
};
template <class T> static Jt<T> lift(const J3<T> &f, int ch, const T &p, const T &p2) {
  Jt<T> o;
  o.v = f.d[0];
  o.d[0] = f.d[1];
  o.d[1] = f.d[2];
  double s = ch ? -2.0 : 2.0;
  T e = s * p;
  o.d[3] = e * f.d[3];
  o.h[0][0] = f.d[4];
  o.h[0][1] = f.d[5];
  o.h[0][3] = e * f.d[6];
  o.h[1][1] = f.d[7];
  o.h[1][3] = e * f.d[8];
  T fc = s * f.d[3];
  o.h[3][3] = fc + 4.0 * (p2 * f.d[9]);
  if (ch) o.h[2][2] = fc;
  return o;
} // c=mu^2 resp. c=1-xi^2-eta^2
template <class T> static Jt<T> lin(const Jt<T> &a, const Jt<T> &b, double s) {
  Jt<T> o;
  auto L = [&](const T &x, const T &y) { return x + s * y; };
  o.v = L(a.v, b.v);
  for (int i = 0; i < 4; i++) {
    o.d[i] = L(a.d[i], b.d[i]);
    for (int j = i; j < 4; j++) o.h[i][j] = L(a.h[i][j], b.h[i][j]);
  }
  return o;
}
// product with k(y3)
template <class T> static Jt<T> mul3(const Jt<T> &f, const T &k, const T &k1, const T &k2) {
  Jt<T> o;
  o.v = k * f.v;
  for (int a = 0; a < 4; a++) {
    o.d[a] = k * f.d[a];
    for (int b = a; b < 4; b++) o.h[a][b] = k * f.h[a][b];
  }
  o.d[3] += k1 * f.v;
  for (int a = 0; a < 3; a++) o.h[a][3] += k1 * f.d[a];
  o.h[3][3] += 2.0 * (k1 * f.d[3]) + k2 * f.v;
  return o;
}
template <class T> static Jt<T> mule(const Jt<T> &f) {
  Jt<T> o;
  o.d[2] = f.v;
  for (int b = 0; b < 4; b++) {
    if (b == 2) o.h[2][2] = 2.0 * f.d[2];
    else if (b < 2) o.h[b][2] = f.d[b];
    else o.h[2][b] = f.d[b];
  }
  return o;
} // product with eta at eta=0
// all components of the metric in the coordinates (t,l,y2,y3), upper triangle; p=mu or xi, c=cos^2 theta
template <class T> static void metricjets(const J3<T> F[10], const T &sg, const T &p, int ch, Jt<T> w[4][4]) {
  T p2 = p * p, one(1.0), n0(0.0), c = ch ? 1.0 - p2 : p2, k12 = 1.0 - 2.0 * c, m2(-2.0), two(2.0);
  J3<T> dE = F[5] - F[4], b = 0.5 * (F[2] + mulc(F[1], k12, m2, n0)), Q = 0.5 * (F[9] + mulc(F[8], k12, m2, n0)), P = 0.5 * (dE + muls(F[7] - F[6], sg)),
        gl = mulc(dE, c, one, n0) + muls(mulc(F[6], k12, m2, n0) + mulc(F[7], 2.0 * c, two, n0), sg);
  auto up = [&](const J3<T> &f) { return lift(f, ch, p, p2); };
  w[0][0] = up(F[0]);
  w[0][1] = up(b);
  w[1][1] = up(gl);
  Jt<T> Bm = up(F[1]), C = up(F[3]), D = up(F[4]), Pj = up(P), Qj = up(Q), Hm = up(F[8]);
  if (!ch) {
    T s2 = 1.0 - p2, s2i = inv(s2), d1 = -(2.0 * p), s4 = s2i * s2i;
    w[0][3] = mul3(Bm, -p, T(-1.0), n0);
    w[0][2] = mul3(C, s2, d1, m2);
    w[1][3] = mul3(Pj, 2.0 * p, two, n0);
    w[1][2] = mul3(Qj, s2, d1, m2);
    w[2][3] = mul3(Hm, -(p * s2), 3.0 * p2 - 1.0, 6.0 * p);
    w[2][2] = mul3(D, s2, d1, m2);
    w[3][3] = lin(up(F[5]), mul3(D, p2 * s2i, 2.0 * (p * s4), 2.0 * ((1.0 + 3.0 * p2) * (s4 * s2i))), 1.0);
  } // mu^2/(1-mu^2)
  else {
    T ci = inv(c);
    Jt<T> Ec = up(mulc(F[5], ci, -(ci * ci), 2.0 * (ci * (ci * ci)))), xE = mul3(Ec, p, one, n0), xH = mul3(Hm, p, one, n0), eE = mule(Ec), eH = mule(Hm),
          exH = mule(xH);
    auto X = [&](const Jt<T> &f) { return mul3(f, p, one, n0); };
    w[0][3] = lin(X(Bm), mule(C), -1.0);
    w[0][2] = lin(mule(Bm), X(C), 1.0);
    w[1][3] = lin(mul3(Pj, -(2.0 * p), m2, n0), mule(Qj), -1.0);
    w[1][2] = lin(X(Qj), mule(Pj), -2.0);
    w[3][3] = lin(lin(D, X(xE), 1.0), exH, -2.0);
    w[2][2] = lin(lin(D, mule(eE), 1.0), exH, 2.0);
    w[2][3] = lin(lin(mule(xE), X(xH), 1.0), mule(eH), -1.0);
  }
}
template <class T>
static void comps(const T F[3][3][3], const T &Rt,
                  J3<T> &o) { // Taylor coefficients in (t,u,c) -> derivatives in (t,l,c); d_l=Rt d_u, Rt=|x|/(1-rb)=u+rb/(1-rb)
  o.d[0] = F[0][0][0];
  o.d[1] = F[1][0][0];
  o.d[2] = Rt * F[0][1][0];
  o.d[3] = F[0][0][1];
  o.d[4] = 2.0 * F[2][0][0];
  o.d[5] = Rt * F[1][1][0];
  o.d[6] = F[1][0][1];
  o.d[7] = Rt * (2.0 * (Rt * F[0][2][0])) + o.d[2];
  o.d[8] = Rt * F[0][1][1];
  o.d[9] = 2.0 * F[0][0][2];
}
static const int NI = 8; // scalars: 0 |J|^2-n^2 (times W^2>0), 1 -det g, 2 nu, 3 g_ll, 4 g_ll g_22-g_l2^2, 5 -g^{tt}, 6 n (times W^2), 7 -g_tt
// 1,3,4,5>0: the metric induced on t=const has positive leading minors (the third one is g^{tt} det g), and det g<0.  So g has signature (-+++) and the slices t=const are spacelike.
struct BaseCache {
  double k[5] = {-9, -9, -9, -9, -9};
  T3 b[2][6][3][3];
  Loc L[12];
};
struct Interior {
  T3 g[4][4], gi[4][4], dg[4][4][4], M[5][5], sc[NI], R;
  bool metriconly = false;
  BaseCache bc[32];
  // centre (t,u,p), half widths h; everything is a function of (t,u,p) on the box
  void eval(const Sol &s, int ch, double t, double u, double p, const double h[3], bool cache = true) {
    B p0(p), pp = p0 * p0, q0 = ch ? B(1.0) - pp : pp, u0(u);
    B c[3] = {B(t), u0, q0};
    Pow Su(u, h[1], 0), Q(p, h[2], ch ? -1.0 : 1.0);
    static thread_local Loc L;
    B wb = B(1.0) - s.rb;
    double key[5] = {t, p, h[0], h[2], double(ch)};
    uint64_t hk = 0;
    for (double v : key) {
      uint64_t q;
      std::memcpy(&q, &v, 8);
      hk = (hk ^ q) * 0x9E3779B97F4A7C15ull;
      hk ^= hk >> 29;
    }
    BaseCache &C = bc[hk & 31];
    if (!cache || std::memcmp(C.k, key, 40)) {
      static thread_local Loc Le[4];
      for (int o = 0; o < 2; o++) {
        T2K b[6];
        baseloc(s.S[o], B(t), q0, h[0], Q.w, Le, b);
        for (int f = 0; f < 6; f++)
          for (int i = 0; i < 3; i++)
            for (int k = 0; i + k < 3; k++) C.b[o][f][i][k] = conv2<T3>(b[f], i, k, h[0], Q, 2);
      }
      for (int f = 0; f < 12; f++) C.L[f].settq(f < 10 ? s.comp[f] : (f == 10 ? s.nu : s.om), c);
      std::memcpy(C.k, key, 40);
      if (bad) C.k[0] = -9;
    }
    T3 U = T3::var(u, h[1], 1), Rt = T3(s.rb * inv(wb)) + U, rho = wb * Rt, sg = rho * rho, pv = T3::var(p, h[2], 2);
    static thread_local J3<T3> f[10];
    for (int k = 0; k < 10; k++) {
      L.copy(C.L[k]);
      L.shs(u0);
      T3 F[3][3][3];
      for (int i = 0; i < 3; i++) {
        Conv<T3> cv(L, i, h[0]);
        for (int j = 0; i + j < 3; j++)
          for (int l = 0; i + j + l < 3; l++) F[i][j][l] = cv.get(j, l, &Su, Q, 1, 2);
      }
      if (TB[k] >= 0)
        for (int i = 0; i < 3; i++)
          for (int l = 0; i + l < 3; l++) {
            const T3 &bo = C.b[0][TB[k]][i][l], &bi = C.b[1][TB[k]][i][l];
            T3 df = bo - bi;
            F[i][0][l] += bi + mulvar(df, u, h[1], 1);
            if (i + l < 2) F[i][1][l] += df;
          } // u*outer+(1-u)*inner boundary values
      comps<T3>(F, Rt, f[k]);
    }
    static thread_local Jt<T3> w[4][4];
    metricjets<T3>(f, sg, pv, ch, w);
    static thread_local T3 dd[4][4][4][4];
    for (int i = 0; i < 4; i++)
      for (int j = i; j < 4; j++) {
        const Jt<T3> &W = w[i][j];
        g[i][j] = g[j][i] = W.v;
        for (int a = 0; a < 4; a++) {
          dg[a][i][j] = dg[a][j][i] = W.d[a];
          for (int d = a; d < 4; d++) dd[a][d][i][j] = dd[a][d][j][i] = dd[d][a][i][j] = dd[d][a][j][i] = W.h[a][d];
        }
      }
    typedef T3 T;
    T det;
    inverse4(g, gi, det);
    if (metriconly) {
      sc[1] = -det;
      sc[5] = -gi[0][0];
      return;
    }
    static thread_local T Gl[4][4][4], Gu[4][4][4], Rm[6][6];
    for (int a = 0; a < 4; a++)
      for (int b = 0; b < 4; b++)
        for (int c = b; c < 4; c++) {
          Gl[a][b][c] = 0.5 * (dg[b][a][c] + dg[c][a][b] - dg[a][b][c]);
          if (c != b) Gl[a][c][b] = Gl[a][b][c];
        }
    for (int a = 0; a < 4; a++)
      for (int b = 0; b < 4; b++)
        for (int c = b; c < 4; c++) {
          T q = gi[a][0] * Gl[0][b][c];
          for (int d = 1; d < 4; d++) fma_(q, gi[a][d], Gl[d][b][c]);
          Gu[a][b][c] = q;
          if (c != b) Gu[a][c][b] = q;
        }
    static const int P[6][2] = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}};
    for (int x = 0; x < 6; x++)
      for (int r = x; r < 6; r++) {
        int a = P[x][0], b = P[x][1], c = P[r][0], d = P[r][1];
        T q = 0.5 * (dd[b][c][a][d] + dd[a][d][b][c] - dd[a][c][b][d] - dd[b][d][a][c]);
        for (int e = 0; e < 4; e++) {
          fma_(q, Gl[e][b][c], Gu[e][a][d]);
          fms_(q, Gl[e][b][d], Gu[e][a][c]);
        }
        Rm[x][r] = q;
        if (r != x) Rm[r][x] = q;
      }
    static const int ix[4][4] = {{-1, 0, 1, 2}, {0, -1, 3, 4}, {1, 3, -1, 5}, {2, 4, 5, -1}};
    T Ric[4][4];
    for (int b = 0; b < 4; b++)
      for (int d = b; d < 4; d++) {
        T q(0.0);
        for (int a = 0; a < 4; a++)
          for (int c = 0; c < 4; c++) {
            if (a == b || c == d) continue;
            int x = ix[a][b], r = ix[c][d];
            if ((a > b) != (c > d)) fms_(q, gi[a][c], Rm[x][r]);
            else fma_(q, gi[a][c], Rm[x][r]);
          }
        Ric[b][d] = Ric[d][b] = q;
      }
    R = T(0.0);
    for (int a = 0; a < 4; a++)
      for (int b = a; b < 4; b++) {
        T q = gi[a][b] * Ric[a][b];
        R += a == b ? q : 2.0 * q;
      }
    T hR = 0.5 * R;
    for (int a = 0; a < 4; a++)
      for (int b = a; b < 4; b++) M[a][b] = M[b][a] = Ric[a][b] - hR * g[a][b];
    // current: 8 pi J^a = (nu d_t + om d_phi)/sqrt(-det g in x,y,z).  dx dy dz=|x|^3 dl dphi dmu resp. |x|^3 dl dxi deta/cos theta.  W=sqrt(-det g) resp. cos theta sqrt(-det g):
    // W 8 pi J^t=|x|^3 nu, W 8 pi J^phi=|x|^3 om, d_phi=xi d_eta in chart 1.  M=[[8 pi T_ab,W 8 pi J_a],[.,W^2 8 pi n]], 8 pi n=R (trace of the Einstein tensor is -R): congruent to 8 pi [[T,J],[J,n]]
    T r3 = rho * sg;
    L.copy(C.L[10]);
    L.shs(u0);
    T nu = Conv<T3>(L, 0, h[0]).get(0, 0, &Su, Q, 1, 2);
    L.copy(C.L[11]);
    L.shs(u0);
    T jo = Conv<T3>(L, 0, h[0]).get(0, 0, &Su, Q, 1, 2), jt = r3 * nu, j2 = r3 * (ch ? mulvar(jo, p, h[2], 2) : jo), W2 = ch ? (pv * pv - 1.0) * det : -det;
    for (int a = 0; a < 4; a++) M[a][4] = M[4][a] = g[a][0] * jt + g[a][2] * j2;
    M[4][4] = R * W2;
    sc[0] = -(jt * M[0][4] + j2 * M[2][4]) - (R * R) * W2;
    sc[1] = -det;
    sc[2] = nu;
    sc[3] = g[1][1];
    sc[4] = g[1][1] * g[2][2] - g[1][2] * g[1][2];
    sc[5] = -gi[0][0];
    sc[6] = M[4][4];
    sc[7] = -g[0][0];
  }
};
// ---- surfaces.  variables (t,p) in the charts of the sphere as above; frame d_t, X_1=d_theta, X_2=d_phi/sin theta (at eta=0: d_eta)
template <class T> struct J2 {
  T c[6];
  J2() {}
  J2(double x) {
    for (int i = 0; i < 6; i++) c[i] = T(0.0);
    c[0] = T(x);
  }
}; // value and derivatives in (t,z): 1,t,z,tt,tz,zz
#define TJ template <class T> static J2<T>
TJ operator+(const J2<T> &a, const J2<T> &b) {
  J2<T> r;
  for (int i = 0; i < 6; i++) r.c[i] = a.c[i] + b.c[i];
  return r;
}
TJ operator-(const J2<T> &a, const J2<T> &b) {
  J2<T> r;
  for (int i = 0; i < 6; i++) r.c[i] = a.c[i] - b.c[i];
  return r;
}
TJ operator*(double k, const J2<T> &b) {
  J2<T> r;
  for (int i = 0; i < 6; i++) r.c[i] = k * b.c[i];
  return r;
}
TJ operator*(const J2<T> &a, const J2<T> &b) {
  J2<T> r;
  r.c[0] = a.c[0] * b.c[0];
  r.c[1] = a.c[1] * b.c[0] + a.c[0] * b.c[1];
  r.c[2] = a.c[2] * b.c[0] + a.c[0] * b.c[2];
  r.c[3] = a.c[3] * b.c[0] + 2.0 * (a.c[1] * b.c[1]) + a.c[0] * b.c[3];
  r.c[4] = a.c[4] * b.c[0] + a.c[1] * b.c[2] + a.c[2] * b.c[1] + a.c[0] * b.c[4];
  r.c[5] = a.c[5] * b.c[0] + 2.0 * (a.c[2] * b.c[2]) + a.c[0] * b.c[5];
  return r;
}
TJ jsqrt(const J2<T> &a) {
  T s = sqrt(a.c[0]), f1 = 0.5 * inv(s), f2 = -(2.0 * (f1 * (f1 * f1)));
  J2<T> r;
  r.c[0] = s;
  r.c[1] = f1 * a.c[1];
  r.c[2] = f1 * a.c[2];
  r.c[3] = f2 * (a.c[1] * a.c[1]) + f1 * a.c[3];
  r.c[4] = f2 * (a.c[1] * a.c[2]) + f1 * a.c[4];
  r.c[5] = f2 * (a.c[2] * a.c[2]) + f1 * a.c[5];
  return r;
} // f''=-1/(4 s^3)=-2 f1^3
// Kerr metric of mass m and rotation parameter a in the variables (v,r,n1,n2,n3), |n|=1 (n=(sin th cos ph, sin th sin ph, cos th)), at n2=0:
// -(1-w)dv^2+2dvdr-2a(dr+w dv)al+Sg dn^2+a^2(1+w)al^2, w=2mr/Sg, Sg=r^2+a^2 n3^2, al=n1 dn2-n2 dn1.
// For tangent vectors Y_i, i>=i0, their second derivatives YY_ij (without the parts from the curvature of the unit sphere), rY = radial derivative of the
// extended map, and a covector l=(lv,lr,lt), lt along (n3,0,-n1), with l(Y_i)=0:  K_ij=(nabla l)(Y_i,Y_j)=-l(D_i Y_j), h_ij=g(Y_i,Y_j), np=g(l,l)
template <class T>
static void kerrform(const T &m, const T &a, const T &r, const T &n1, const T &n3v, const T Yt[3][5], const T YY[3][3][5], const T rY[5], const T l[3], int i0,
                     T K[3][3], T hk[3][3], T &np) {
  T n0(0.0), r2 = r * r, n12 = n1 * n1, n32 = n3v * n3v, a2 = a * a, Sg = r2 + a2 * n32, iS = inv(Sg), w = 2.0 * (m * (r * iS)), ra = r2 + a2, ww = 1.0 + w;
  const T &Nv = l[0], &Nr = l[1], &Nt = l[2];
  T Uv = (a2 * (n12 * Nv) + ra * Nr) * iS, Ur = (ra * Nv + (ra - 2.0 * (m * r)) * Nr) * iS, Ut = Nt * iS, Uy = (a * (n1 * (Nv + Nr))) * iS;
  np = Nv * Uv + Nr * Ur + Nt * Ut;
  T NL[5] = {Nv, Nr, Nt * n3v, n0, -(Nt * n1)}, NU[5] = {Uv, Ur, Ut * n3v, Uy, -(Ut * n1)};
  T gk[5][5], dk[5][5][5];
  for (auto &u : gk)
    for (auto &v : u) v = n0;
  for (auto &u : dk)
    for (auto &v : u)
      for (auto &q : v) q = n0;
  T wr = m * (2.0 * iS - 4.0 * (r2 * (iS * iS))), w3 = -(m * (a2 * (4.0 * ((r * n3v) * (iS * iS))))), aw = a * w, A2 = a2 * ww;
  const T &al = n1; // al=(0,n1,0) in (dn1,dn2,dn3)
  gk[0][0] = w - 1.0;
  gk[0][1] = T(1.0);
  gk[0][3] = -(aw * al);
  gk[1][3] = -(a * al);
  gk[2][2] = Sg;
  gk[3][3] = Sg + A2 * (al * al);
  gk[4][4] = Sg;
  T Sr = 2.0 * r, Sz = 2.0 * (a2 * n3v);
  auto dd2 = [&](int k, const T &wk, const T &Sk) {
    dk[k][0][0] = wk;
    dk[k][0][3] = -(a * (wk * al));
    dk[k][2][2] = Sk;
    dk[k][3][3] = Sk + a2 * (wk * (al * al));
    dk[k][4][4] = Sk;
  };
  dd2(1, wr, Sr);
  dd2(4, w3, Sz);
  dk[2][0][3] = -aw;
  dk[2][1][3] = -a;
  dk[2][3][3] = 2.0 * (A2 * al);
  dk[3][0][2] = aw;
  dk[3][1][2] = a;
  dk[3][2][3] = -(A2 * al);
  for (int i = 0; i < 5; i++)
    for (int j = 0; j < i; j++) {
      gk[i][j] = gk[j][i];
      for (int k = 0; k < 5; k++) dk[k][i][j] = dk[k][j][i];
    }
  T ND[5][5], Nd[5][5];
  for (int p = 0; p < 5; p++)
    for (int c = 0; c < 5; c++) {
      T u(0.0), v(0.0);
      for (int d = 0; d < 5; d++) {
        fma_(u, dk[p][d][c], NU[d]);
        fma_(v, NU[d], dk[d][p][c]);
      }
      ND[p][c] = u;
      Nd[p][c] = v;
    }
  T nr(0.0);
  for (int A = 0; A < 5; A++) fma_(nr, NL[A], rY[A]);
  for (int i = i0; i < 3; i++)
    for (int j = i; j < 3; j++) {
      T u(0.0);
      for (int p = 0; p < 5; p++)
        for (int c = 0; c < 5; c++)
          if (Yt[i][p].nz && Yt[j][c].nz) u += (Yt[i][p] * Yt[j][c]) * (ND[p][c] + ND[c][p] - Nd[p][c]);
      T k = 0.5 * u;
      for (int A = 0; A < 5; A++) fma_(k, NL[A], YY[i][j][A]);
      k = -k;
      if (i == j && i > 0) k += nr;
      K[i][j] = K[j][i] = k;
      T hh(0.0);
      for (int p = 0; p < 5; p++)
        for (int c = 0; c < 5; c++)
          if (gk[p][c].nz) fma_(hh, gk[p][c], Yt[i][p] * Yt[j][c]);
      hk[i][j] = hk[j][i] = hh;
    }
}
static const int NS =
    14; // scalars: 0 |j|^2-n^2, 1 -S.K+ (both scaled), 2 -det h, 3 nuS, 4 |N-|^2, 5 |N+|^2, 6 Y, 7 Z, 8 jac*sqrt(Y), 9 h_22, 10 h_11 h_22-h_12^2, 11 -h_00, 12 nS (scaled), 13 R
struct Surface {
  typedef S3 T;
  T h[3][3], hk[3][3], Km[3][3], Kp[3][3], M[4][4], sc[NS],
      nv; // nv>0: r of the surface decreases with v at fixed Kerr angles.  The unit normals point from the body into the vacuum
  void eval(const Sol &s, int side, int ch, double t, double p, const double hw[2]) {
    const Side &sd = s.S[side];
    B p0(p), pp = p0 * p0, q0 = ch ? B(1.0) - pp : pp;
    Pow Q(p, hw[1], ch ? -1.0 : 1.0);
    T pv = T::var(p, hw[1], 1), ot = sqrt(1.0 - pv * pv), z = ch ? ot : pv, x = ch ? pv : ot;
    double ht = hw[0];
    static const double fc[3] = {1, 1, 2};
    static thread_local Loc Le[4], Lo[4], L;
    T2K b[6], bo[6];
    baseloc(sd, B(t), q0, ht, Q.w, Le, b);
    baseloc(s.S[1 - side], B(t), q0, ht, Q.w, Lo, bo);
    B c[3] = {B(t), B(0.0), q0};
    auto poly = [&](const P3 &f, int i = 0, int k = 0) -> T {
      L.set(f, c);
      return Conv<T>(L, i, ht).get(0, k, nullptr, Q, -1, 1);
    };
    auto bs = [&](int k, int i, int j) -> T { return conv2<T>(b[k], i, j, ht, Q, 1); };
    // body side: components with first derivatives at u=1 (outer) or u=0 (inner)
    B wb = B(1.0) - s.rb, rho = side ? s.rb : B(1.0);
    T Rt(rho * inv(wb)), sg(rho * rho), n0(0.0);
    J3<T> f[10];
    double su = side ? -1.0 : 1.0;
    for (int k = 0; k < 10; k++) {
      J3<T> &J = f[k] = J3<T>(0.0);
      J.d[0] = poly(sd.val[k]);
      J.d[1] = poly(sd.val[k], 1, 0);
      J.d[3] = poly(sd.val[k], 0, 1);
      T du = poly(sd.du[k]);
      if (TB[k] >= 0) {
        int q = TB[k];
        T b0 = bs(q, 0, 0);
        J.d[0] += b0;
        J.d[1] += bs(q, 1, 0);
        J.d[3] += bs(q, 0, 1);
        du += su * (b0 - conv2<T>(bo[q], 0, 0, ht, Q, 1));
      }
      J.d[2] = Rt * du;
    }
    Jt<T> w[4][4];
    metricjets<T>(f, sg, pv, ch, w);
    T g[4][4], gi[4][4], det;
    for (int i = 0; i < 4; i++)
      for (int j = i; j < 4; j++) g[i][j] = g[j][i] = w[i][j].v;
    inverse4(g, gi, det);
    T nm = gi[1][1], inm = inv(sqrt(nm));
    auto dg = [&](int a, int i, int j) -> const T & { return i <= j ? w[i][j].d[a] : w[j][i].d[a]; };
    static const int tg[3] = {0, 2, 3};
    T Kc[4][4];
    double eps = side ? -1.0 : 1.0; // K_ij=nabla_i N_j=-N_l Gamma^l_ij, N=eps dl/|dl|
    for (int i : tg)
      for (int j : tg)
        if (j >= i) {
          T q(0.0);
          for (int a = 0; a < 4; a++) q += gi[1][a] * (dg(i, a, j) + dg(j, a, i) - dg(a, i, j));
          Kc[i][j] = Kc[j][i] = (-0.5 * eps) * (q * inm);
        }
    T f1 = ch ? z : -x, f2 = ch ? T(1.0) : inv(x);
    T fr[3] = {T(1.0), f1, f2};
    static const int co[3] = {0, 3, 2};
    for (int i = 0; i < 3; i++)
      for (int j = i; j < 3; j++) Km[i][j] = Km[j][i] = (fr[i] * fr[j]) * Kc[co[i]][co[j]]; // d_theta=-sin d_mu resp. cos d_xi ; d_phi/sin resp. d_eta
    // induced metric from the boundary functions
    T x2 = x * x, z2 = z * z, xz = x * z;
    h[0][0] = bs(0, 0, 0);
    h[0][1] = bs(1, 0, 0) * xz;
    h[0][2] = bs(2, 0, 0) * x;
    h[1][1] = bs(3, 0, 0) * z2 + bs(4, 0, 0) * x2;
    h[1][2] = bs(5, 0, 0) * (x2 * z);
    h[2][2] = bs(3, 0, 0);
    for (int i = 0; i < 3; i++)
      for (int j = 0; j < i; j++) h[i][j] = h[j][i];
    // vacuum side, coordinates (v,r,n1,n2,n3) with |n|=1
    auto em = [&](int f, int i, int j) -> T { return (fc[i] * fc[j]) * Conv<T>(Le[f], i, ht).get(0, j, nullptr, Q, -1, 1); }; // derivatives d_t^i d_c^j
    auto jz = [&](int f) {
      J2<T> r;
      T fq = em(f, 0, 1);
      r.c[0] = em(f, 0, 0);
      r.c[1] = em(f, 1, 0);
      r.c[2] = 2.0 * (z * fq);
      r.c[3] = em(f, 2, 0);
      r.c[4] = 2.0 * (z * em(f, 1, 1));
      r.c[5] = 2.0 * fq + 4.0 * (z2 * em(f, 0, 2));
      return r;
    };
    J2<T> Rj = jz(0), V = jz(1), m = jz(2), Ph = jz(3), zJ(0.0), qJ(0.0), one(1.0);
    zJ.c[0] = z;
    zJ.c[2] = T(1.0);
    qJ.c[0] = z2;
    qJ.c[2] = 2.0 * z;
    qJ.c[5] = T(2.0);
    J2<T> sJ = one - qJ, Yj = one - 2.0 * (qJ * m) - qJ * (sJ * (m * m)), si = jsqrt(Yj), n3 = zJ * (one + sJ * m);
    T dY[4][5], ddY[4][4][5];
    for (auto &u : dY)
      for (auto &v : u) v = n0;
    for (auto &u : ddY)
      for (auto &v : u)
        for (auto &w : v) w = n0;
    const J2<T> *fu[3] = {&V, &Rj, &n3};
    int po[3] = {0, 1, 4};
    for (int k = 0; k < 3; k++) {
      int A = po[k];
      const T *c = fu[k]->c;
      dY[0][A] = c[1];
      dY[3][A] = c[2];
      ddY[0][0][A] = c[3];
      ddY[0][3][A] = c[4];
      ddY[3][3][A] = c[5];
    }
    const T *S = si.c, *F = Ph.c;
    dY[0][2] = S[1] * x;
    dY[1][2] = S[0];
    dY[3][2] = S[2] * x;
    dY[0][3] = S[0] * (x * F[1]);
    dY[2][3] = S[0];
    dY[3][3] = S[0] * (x * F[2]);
    ddY[0][0][2] = x * (S[3] - S[0] * (F[1] * F[1]));
    ddY[0][1][2] = S[1];
    ddY[0][2][2] = -(S[0] * F[1]);
    ddY[0][3][2] = x * (S[4] - S[0] * (F[1] * F[2]));
    ddY[1][3][2] = S[2];
    ddY[2][3][2] = -(S[0] * F[2]);
    ddY[3][3][2] = x * (S[5] - S[0] * (F[2] * F[2]));
    ddY[0][0][3] = x * (2.0 * (S[1] * F[1]) + S[0] * F[3]);
    ddY[0][1][3] = S[0] * F[1];
    ddY[0][2][3] = S[1];
    ddY[0][3][3] = x * (S[1] * F[2] + S[2] * F[1] + S[0] * F[4]);
    ddY[1][3][3] = S[0] * F[2];
    ddY[2][3][3] = S[2];
    ddY[3][3][3] = x * (2.0 * (S[2] * F[2]) + S[0] * F[5]);
    T Yt[3][5];
    for (int i = 0; i < 3; i++)
      for (int A = 0; A < 5; A++) {
        if (i == 0) Yt[i][A] = dY[0][A];
        else if (i == 2) Yt[i][A] = dY[2][A];
        else Yt[i][A] = z * dY[1][A] - x * dY[3][A];
      }
    T r = Rj.c[0], n1 = x * S[0], n3v = n3.c[0], t0 = n3v * Yt[0][2] - n1 * Yt[0][4], t1 = n3v * Yt[1][2] - n1 * Yt[1][4], np;
    T NL[3] = {t0 * Yt[1][1] - Yt[0][1] * t1, Yt[0][0] * t1 - t0 * Yt[1][0], Yt[0][1] * Yt[1][0] - Yt[0][0] * Yt[1][1]};
    nv = NL[0];
    if (side)
      for (T &q : NL) q = -q; // NL_r=jac>0: towards larger r; at the inner surface the vacuum has smaller r
    {
      T YY[3][3][5], rY[5];
      for (int A = 0; A < 5; A++) {
        YY[0][0][A] = ddY[0][0][A];
        YY[0][1][A] = z * ddY[0][1][A] - x * ddY[0][3][A];
        YY[0][2][A] = ddY[0][2][A];
        YY[1][1][A] = z2 * ddY[1][1][A] + x2 * ddY[3][3][A] - 2.0 * (xz * ddY[1][3][A]);
        YY[1][2][A] = z * ddY[1][2][A] - x * ddY[2][3][A];
        YY[2][2][A] = ddY[2][2][A];
        rY[A] = x * dY[1][A] + z * dY[3][A];
      }
      kerrform<T>(T(sd.M), T(sd.a), r, n1, n3v, Yt, YY, rY, NL, 0, Kp, hk, np);
      T inp = inv(sqrt(np));
      for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) Kp[i][j] = Kp[i][j] * inp;
    }
    // layer: 8 pi S = -(L - h tr L), L=K+ - K- ; M=[[8 pi S_ab, w j_a],[w j_b, w^2 nS]], w=sqrt(-det h)
    T cf[3][3], Lk[3][3];
    for (int i = 0; i < 3; i++)
      for (int j = i; j < 3; j++) {
        int a1 = (i + 1) % 3, a2_ = (i + 2) % 3, b1 = (j + 1) % 3, b2 = (j + 2) % 3;
        cf[i][j] = cf[j][i] = h[a1][b1] * h[a2_][b2] - h[a1][b2] * h[a2_][b1];
        Lk[i][j] = Lk[j][i] = Kp[i][j] - Km[i][j];
      }
    T dh = h[0][0] * cf[0][0] + h[0][1] * cf[0][1] + h[0][2] * cf[0][2], id = inv(dh), tr(0.0), md = -dh;
    for (int i = 0; i < 3; i++)
      for (int j = 0; j < 3; j++) fma_(tr, cf[i][j], Lk[i][j]);
    tr = tr * id;
    T nS = -(2.0 * tr);
    for (int i = 0; i < 3; i++)
      for (int j = i; j < 3; j++) M[i][j] = M[j][i] = h[i][j] * tr - Lk[i][j];
    T js = poly(sd.nuS), jp = x * poly(sd.omS);
    for (int i = 0; i < 3; i++) M[i][3] = M[3][i] = h[i][0] * js + h[i][2] * jp;
    M[3][3] = nS * md;
    sc[0] = -(js * M[0][3] + jp * M[2][3]) - (nS * nS) * md;
    T sk(0.0);
    {
      T W[3][3];
      for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) {
          T u(0.0);
          for (int k = 0; k < 3; k++) fma_(u, cf[i][k], M[k][j]);
          W[i][j] = u;
        }
      for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) {
          T u(0.0);
          for (int k = 0; k < 3; k++) fma_(u, W[i][k], cf[k][j]);
          fma_(sk, u, Kp[i][j]);
        }
    }
    sc[1] = -sk;
    sc[2] = md;
    sc[3] = js;
    sc[4] = nm;
    sc[5] = np;
    sc[6] = Yj.c[0];
    {
      T mq = em(2, 0, 1), mm = m.c[0];
      sc[7] = 1.0 + (1.0 - z2) * mm - 2.0 * (z2 * mm) + 2.0 * ((z2 * (1.0 - z2)) * mq);
      sc[8] = V.c[1] * sc[7] - 2.0 * ((x2 * z2) * (em(1, 0, 1) * m.c[1]));
    }
    sc[9] = h[2][2];
    sc[10] = h[1][1] * h[2][2] - h[1][2] * h[1][2];
    sc[11] = -h[0][0];
    sc[12] = nS * md;
    sc[13] = r;
  }
};
#include "global.h"
