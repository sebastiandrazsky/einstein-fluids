// Program 1: box tests for the conditions M1 to M16 (CONDITIONS.md) of a thick shell between Schwarzschild (mass m, inside) and Kerr (mass 1, spin a, outside).
// Taylor models: polynomial of degree <= K in the normalised box variables d0,d1,d2 in [-1,1] (tau, u, X) with double coefficients, plus a radius r that contains the
// truncation error and all rounding errors (IEEE double, round to nearest).   c++ -O2 -std=c++17 -ffp-contract=off -shared -fPIC cert.cpp -o cert.so   (no fast-math)
// Position in the shell: rho=rb+(1-rb)u, u in [0,1]; polar angle by X in [0,1]: sin=2X/(1+X^2), cos=(1-X^2)/(1+X^2) (X=0 pole, X=1 equator); y=0.  See OBJECT in certify.py.
#include <cmath>
#include <cstring>
#include <cstdio>
#include <vector>
#include <algorithm>
#include <array>
#ifndef KD
#define KD 4
#endif
struct I {
  double l, h;
  I() {}
  I(double x) : l(x), h(x) {}
  I(double a, double b) : l(a), h(b) {}
};
static inline double up(double x) { return x + std::fabs(x) * 0x1p-51 + 1e-290; }
static inline double dn(double x) { return x - std::fabs(x) * 0x1p-51 - 1e-290; }
static inline I operator+(I a, I b) { return I(dn(a.l + b.l), up(a.h + b.h)); }
static inline I operator-(I a, I b) { return I(dn(a.l - b.h), up(a.h - b.l)); }
static inline I operator-(I a) { return I(-a.h, -a.l); }
static inline I operator*(I a, I b) {
  double p = a.l * b.l, q = a.l * b.h, r = a.h * b.l, s = a.h * b.h;
  return I(dn(std::min(std::min(p, q), std::min(r, s))), up(std::max(std::max(p, q), std::max(r, s))));
}
static const double NaN = std::nan("");
static inline I inv(I a) {
  if (!(a.l > 0 || a.h < 0)) return I(NaN, NaN);
  return I(dn(1 / a.h), up(1 / a.l));
}
static inline double mag(I a) { return std::max(std::fabs(a.l), std::fabs(a.h)); }
static inline double midp(I a) { return 0.5 * (a.l + a.h); }
static inline double radp(I a) {
  double m = midp(a);
  return up(std::max(up(a.h - m), up(m - a.l)));
}
// ---- Taylor models
static const int K = KD, NC = (KD + 1) * (KD + 2) * (KD + 3) / 6;
struct Ind {
  int e[NC][3], dg[NC], id[KD + 1][KD + 1][KD + 1], pr[NC][NC], off[KD + 3];
  Ind() {
    int n = 0;
    for (int d = 0; d <= K; d++) {
      off[d] = n;
      for (int a = d; a >= 0; a--)
        for (int b = d - a; b >= 0; b--) {
          int c = d - a - b;
          e[n][0] = a;
          e[n][1] = b;
          e[n][2] = c;
          dg[n] = d;
          id[a][b][c] = n;
          n++;
        }
    }
    off[K + 1] = off[K + 2] = n;
    for (int i = 0; i < NC; i++)
      for (int j = 0; j < NC; j++) pr[i][j] = dg[i] + dg[j] <= K ? id[e[i][0] + e[j][0]][e[i][1] + e[j][1]][e[i][2] + e[j][2]] : -1;
  }
};
static const Ind IN;
static const double UR = 0x1p-52, GR = 1 + 0x1p-44; // UR: twice the unit roundoff ; GR: absorbs the rounding in the computation of the radii
struct TM {
  double c[NC];
  double r;
  TM() {}
  TM(double x) {
    for (int i = 1; i < NC; i++) c[i] = 0;
    c[0] = x;
    r = 0;
  }
  TM(I a) {
    for (int i = 1; i < NC; i++) c[i] = 0;
    c[0] = midp(a);
    r = radp(a);
  }
  double norm() const {
    double s = 0;
    for (int i = 0; i < NC; i++) s += std::fabs(c[i]);
    return s;
  }
};
static inline TM operator+(const TM &a, const TM &b) {
  TM o;
  double s = 0;
  for (int i = 0; i < NC; i++) {
    o.c[i] = a.c[i] + b.c[i];
    s += std::fabs(o.c[i]);
  }
  o.r = (a.r + b.r + UR * s) * GR;
  return o;
}
static inline TM operator-(const TM &a, const TM &b) {
  TM o;
  double s = 0;
  for (int i = 0; i < NC; i++) {
    o.c[i] = a.c[i] - b.c[i];
    s += std::fabs(o.c[i]);
  }
  o.r = (a.r + b.r + UR * s) * GR;
  return o;
}
static inline TM operator-(const TM &a) {
  TM o;
  for (int i = 0; i < NC; i++) o.c[i] = -a.c[i];
  o.r = a.r;
  return o;
}
static inline TM scale(double k, const TM &a) {
  TM o;
  double s = 0;
  for (int i = 0; i < NC; i++) {
    o.c[i] = k * a.c[i];
    s += std::fabs(o.c[i]);
  }
  o.r = (std::fabs(k) * a.r + UR * s) * GR;
  return o;
}
static __attribute__((noinline)) TM operator*(const TM &a, const TM &b) {
  TM o;
  double A[KD + 1], B[KD + 1], sa = 0, sb = 0;
  for (int d = 0; d <= K; d++) {
    A[d] = B[d] = 0;
    for (int i = IN.off[d]; i < IN.off[d + 1]; i++) {
      A[d] += std::fabs(a.c[i]);
      B[d] += std::fabs(b.c[i]);
    }
    sa += A[d];
    sb += B[d];
  }
  for (int i = 0; i < NC; i++) o.c[i] = a.c[0] * b.c[i];
  for (int i = 1; i < NC; i++) {
    double x = a.c[i];
    if (x == 0) continue;
    const int *p = IN.pr[i];
    int n = IN.off[K - IN.dg[i] + 1];
    for (int j = 0; j < n; j++) o.c[p[j]] += x * b.c[j];
  }
  double t = 0;
  for (int d = 1; d <= K; d++)
    for (int e = K + 1 - d; e <= K; e++) t += A[d] * B[e];
  o.r = (t + a.r * sb + b.r * sa + a.r * b.r + (NC + 2) * UR * (sa * sb)) * GR + 1e-290;
  return o;
}
static inline double low(const TM &a) {
  double s = a.r;
  for (int i = 1; i < NC; i++) s += std::fabs(a.c[i]);
  return a.c[0] - s * GR - UR * std::fabs(a.c[0]);
}
static TM nanTM() {
  TM t(NaN);
  t.r = NaN;
  return t;
}
static TM series(const TM &a, const double *co, double rem) {
  TM s(co[K]);
  for (int k = K - 1; k >= 0; k--) s = s * a + TM(co[k]);
  s.r = (s.r + rem) * GR;
  return s;
}
static double ipow(double x, int n) {
  double r = 1;
  for (int i = 0; i < n; i++) r *= x;
  return r;
} // relative error < n*2^-53
static TM inv(const TM &a) {
  double a0 = a.c[0];
  if (!(a0 != 0)) return nanTM();
  TM u = scale(1 / a0, a);
  u = u - TM(1.0);
  double rho = (u.norm() + u.r) * GR;
  if (!(rho < 1)) return nanTM();
  double co[KD + 1];
  for (int k = 0; k <= K; k++) co[k] = k % 2 ? -1 : 1;
  double rem = ipow(rho, K + 1) / (1 - rho) * (1 + 1e-12);
  return scale(1 / a0, series(u, co, rem));
} // 1/a=(1/a0)/(a/a0): u is a rigorous model of a*fl(1/a0)-1
static TM sqrt(const TM &a) {
  double a0 = a.c[0];
  if (!(a0 > 0)) return nanTM();
  double w = 1 / std::sqrt(a0), w2 = w * w;
  TM u = scale(w2, a);
  u = u - TM(1.0);
  double rho = (u.norm() + u.r) * GR;
  if (!(rho < 1)) return nanTM();
  double co[KD + 2];
  co[0] = 1;
  for (int k = 0; k <= K; k++) co[k + 1] = co[k] * (0.5 - k) / (k + 1);
  double rem = std::fabs(co[K + 1]) * ipow(rho, K + 1) / (ipow(1 - rho, K) * std::sqrt(1 - rho)) * (1 + 1e-12);
  TM s = series(u, co, rem);
  s = scale(1 / w, s);
  s.r = (s.r + 4 * UR * (s.norm() + s.r)) * GR;
  return s;
} // sqrt(a)=sqrt(a w2)/sqrt(w2), and sqrt(w2)=w up to 2 ulp, 1/w up to 1 ulp
static inline TM operator*(double s, const TM &a) { return scale(s, a); }
// second-order jets in three variables: value,0,1,2,00,01,02,11,12,22 (derivatives)
template <class T> struct J3 {
  T c[10];
  J3() {}
  J3(double x) {
    c[0] = T(x);
    for (int i = 1; i < 10; i++) c[i] = T(0.0);
  }
};
static const int IX[3][3] = {{4, 5, 6}, {5, 7, 8}, {6, 8, 9}};
#define TT template <class T> static inline
TT J3<T> operator+(const J3<T> &a, const J3<T> &b) {
  J3<T> r;
  for (int i = 0; i < 10; i++) r.c[i] = a.c[i] + b.c[i];
  return r;
}
TT J3<T> operator-(const J3<T> &a, const J3<T> &b) {
  J3<T> r;
  for (int i = 0; i < 10; i++) r.c[i] = a.c[i] - b.c[i];
  return r;
}
TT J3<T> operator-(const J3<T> &a) {
  J3<T> r;
  for (int i = 0; i < 10; i++) r.c[i] = -a.c[i];
  return r;
}
template <class T> static J3<T> operator*(const J3<T> &a, const J3<T> &b) {
  J3<T> r;
  r.c[0] = a.c[0] * b.c[0];
  for (int i = 1; i < 4; i++) r.c[i] = a.c[i] * b.c[0] + a.c[0] * b.c[i];
  for (int i = 0; i < 3; i++)
    for (int j = i; j < 3; j++) {
      int k = IX[i][j];
      T s = (i == j) ? (a.c[1 + i] * b.c[1 + i]) + (a.c[1 + i] * b.c[1 + i]) : a.c[1 + i] * b.c[1 + j] + a.c[1 + j] * b.c[1 + i];
      r.c[k] = a.c[k] * b.c[0] + a.c[0] * b.c[k] + s;
    }
  return r;
}
TT J3<T> scale(double s, const J3<T> &a) {
  J3<T> r;
  for (int i = 0; i < 10; i++) r.c[i] = scale(s, a.c[i]);
  return r;
}
TT J3<T> operator*(double s, const J3<T> &a) { return scale(s, a); }
TT J3<T> operator+(double s, const J3<T> &a) { return J3<T>(s) + a; }
TT J3<T> operator-(double s, const J3<T> &a) { return J3<T>(s) - a; }
template <class T> static J3<T> comp(const J3<T> &a, const T &f, const T &f1, const T &f2) {
  J3<T> r;
  r.c[0] = f;
  for (int i = 1; i < 4; i++) r.c[i] = f1 * a.c[i];
  for (int i = 0; i < 3; i++)
    for (int j = i; j < 3; j++) {
      int k = IX[i][j];
      r.c[k] = f2 * (a.c[1 + i] * a.c[1 + j]) + f1 * a.c[k];
    }
  return r;
}
template <class T> static J3<T> inv(const J3<T> &a) {
  T i = inv(a.c[0]);
  T i2 = i * i;
  return comp(a, i, -i2, scale(2.0, i2 * i));
}
template <class T> static J3<T> sqrt(const J3<T> &a) {
  T s = sqrt(a.c[0]);
  T i = inv(s);
  return comp(a, s, scale(0.5, i), scale(-0.25, i * i * i));
}
typedef TM T;
static T var(double c, double h, int i) {
  T t(c);
  t.c[1 + i] = h;
  t.r = 0;
  return t;
}
// ---- the data.  Unknowns X=[P(10,nb,nt),Eo(4,nqo,nte),Ei(4,nqi,nte),nu(nb),om(nb,ntw),nuSo(nqs),omSo(nqs,ntw),nuSi(nqs),omSi(nqs,ntw)], all doubles taken as exact numbers; Mo=1
struct Side {
  int nq;
  double a, M, R0, R1, rho;
  std::vector<double> E, nuS, omS;
};
struct Sol {
  int nr, nc, nt, nte, ntw, nqs, nb;
  double rb, As;
  Side sd[2];
  std::vector<double> P, nu, om;
  std::vector<int> ij;
} S; // sd[0] outer (Kerr 1,a ; rho=1), sd[1] inner (Kerr m,0 ; rho=rb)
extern "C" int setsol(const int *dg, const double *pr, const double *X, int nx) { // dg: nr,nc,nt,nqo,nqi,nte,ntw,nqs,tri ; pr: a,m,R0,R1,r0,r1,rb,Ascale
  S.nr = dg[0];
  S.nc = dg[1];
  S.nt = dg[2];
  S.nte = dg[5];
  S.ntw = dg[6];
  S.nqs = dg[7];
  int n = std::max(S.nr, 1);
  S.ij.clear();
  for (int j = 0; j <= S.nc; j++)
    for (int i = 0; i <= S.nr; i++)
      if (!dg[8] || i * (S.nc + 1) + j * n <= n * (S.nc + 1)) {
        S.ij.push_back(i);
        S.ij.push_back(j);
      }
  S.nb = S.ij.size() / 2;
  S.rb = pr[6];
  S.As = pr[7];
  S.sd[0] = {dg[3], pr[0], 1.0, pr[2], pr[3], 1.0, {}, {}, {}};
  S.sd[1] = {dg[4], 0.0, pr[1], pr[4], pr[5], pr[6], {}, {}, {}};
  long need = 10L * S.nb * S.nt + 4L * (dg[3] + dg[4]) * S.nte + S.nb * (1 + S.ntw) + 2 * S.nqs * (1 + S.ntw);
  if (need != nx || S.nb > 60 || S.nt < 1 || S.nte < 1 || !(S.rb > 0 && S.rb < 1) || !(pr[1] >= 0)) return 1;
  for (int i = 0; i < nx; i++)
    if (!std::isfinite(X[i])) return 1;
  for (int i = 0; i < 8; i++)
    if (!std::isfinite(pr[i])) return 1;
  const double *p = X;
  auto tk = [&](std::vector<double> &v, int k) {
    v.assign(p, p + k);
    p += k;
  };
  tk(S.P, 10 * S.nb * S.nt);
  tk(S.sd[0].E, 4 * dg[3] * S.nte);
  tk(S.sd[1].E, 4 * dg[4] * S.nte);
  tk(S.nu, S.nb);
  tk(S.om, S.nb * S.ntw);
  for (int s = 0; s < 2; s++) {
    tk(S.sd[s].nuS, S.nqs);
    tk(S.sd[s].omS, S.nqs * S.ntw);
  }
  return p - X == nx ? 0 : 1;
}
// binomials, Chebyshev Taylor coefficients, models in tau
static double bin(int n, int k) {
  double r = 1;
  for (int i = 0; i < k; i++) r = r * (n - i) / (i + 1);
  return r;
}
static const double FA[6] = {1, 1, 2, 6, 24, 120};
// Taylor coefficients at x of T_k(2x-1): t[k*W+d]
static void cheT(int n, I x, I *t, int W) {
  for (int i = 0; i < n * W; i++) t[i] = I(0.0);
  I y = I(2.0) * x - I(1.0);
  t[0] = I(1.0);
  if (n > 1) {
    t[W] = y;
    t[W + 1] = I(2.0);
  }
  for (int k = 1; k + 1 < n; k++)
    for (int d = 0; d <= k + 1 && d < W; d++) {
      I s = y * t[k * W + d];
      if (d > 0) s = s + I(2.0) * t[k * W + d - 1];
      t[(k + 1) * W + d] = I(2.0) * s - t[(k - 1) * W + d];
    }
}
static void mulpoly(std::vector<I> &c, const I *p, int np) {
  for (int a = (int)c.size() - 1; a >= 0; a--) {
    I s(0.0);
    for (int j = 0; j < np && j <= a; j++) s = s + p[j] * c[a - j];
    c[a] = s;
  }
}
// model in tau (variable 0) of the a-th derivative of a polynomial given by Taylor coefficients c at the centre, box half width h
struct T1 {
  double c[KD + 1];
  double r;
};
static T1 tmodel(const std::vector<I> &c, int a, double h) {
  T1 o;
  o.r = 0;
  I hp(1.0);
  int n = c.size();
  for (int j = 0; j <= K; j++) o.c[j] = 0;
  for (int j = 0; a + j < n; j++) {
    I v = I(FA[a] * bin(a + j, a)) * c[a + j] * hp;
    if (j <= K) {
      o.c[j] = midp(v);
      o.r = up(o.r + radp(v));
    } else o.r = up(o.r + mag(v));
    hp = hp * I(h);
  }
  return o;
}
struct TimeData {
  T tau;
  std::vector<T1> G, Gom, GE[2], GomS[2];
}; // G[(k*nb+b)*3+a], Gom[b], GE[side][(i*nq+al)*4+a], GomS[side][b]
static TimeData timedata(double tc, double h) {
  TimeData D;
  D.tau = var(tc, h, 0);
  I T0(tc);
  I dr = I(S.sd[0].R1) - I(S.sd[0].R0), r = I(S.sd[0].R0) + dr * T0;
  I p1[2] = {r, dr}, p2[3] = {r * r, I(2.0) * r * dr, dr * dr}, p4[3] = {I(4.0) * T0 * (I(1.0) - T0), I(4.0) - I(8.0) * T0, I(-4.0)};
  int na = S.nt + 2, ne = S.nte + 2, nw = std::max(S.ntw, 1);
  std::vector<I> c(S.nt * na), e(S.nte * ne), w(nw * nw);
  cheT(S.nt, T0, c.data(), na);
  cheT(S.nte, T0, e.data(), ne);
  cheT(nw, T0, w.data(), nw);
  for (int k = 0; k < 10; k++)
    for (int b = 0; b < S.nb; b++) {
      std::vector<I> o(na);
      for (int a = 0; a < na; a++) {
        I s(0.0);
        for (int n = a; n < S.nt; n++) s = s + I(S.P[(k * S.nb + b) * S.nt + n]) * c[n * na + a];
        if (k == 0) s = I(S.As) * s;
        o[a] = s;
      }
      if (k < 4) mulpoly(o, p1, 2);
      else mulpoly(o, p2, 3);
      for (int a = 0; a < 3; a++) D.G.push_back(tmodel(o, a, h));
    }
  for (int q = 0; q < 2; q++) {
    const Side &Q = S.sd[q];
    I d = I(Q.R1) - I(Q.R0), R = I(Q.R0) + d * T0;
    for (int i = 0; i < 4; i++)
      for (int al = 0; al < Q.nq; al++) {
        std::vector<I> o(ne);
        for (int a = 0; a < ne; a++) {
          I s(0.0);
          for (int n = a; n < S.nte; n++) s = s + I(Q.E[(i * Q.nq + al) * S.nte + n]) * e[n * ne + a];
          o[a] = s;
        }
        if (i == 0) mulpoly(o, p4, 3);
        if (i == 0 && al == 0) {
          o[0] = o[0] + R;
          o[1] = o[1] + d;
        }
        for (int a = 0; a < 4; a++) D.GE[q].push_back(tmodel(o, a, h));
      }
  }
  auto small = [&](const std::vector<double> &co, int nb, std::vector<T1> &out) {
    int nn = S.ntw;
    for (int b = 0; b < nb; b++) {
      std::vector<I> o(nn);
      for (int a = 0; a < nn; a++) {
        I s(0.0);
        for (int n = a; n < nn; n++) s = s + I(co[b * nn + n]) * w[n * nn + a];
        o[a] = s;
      }
      out.push_back(tmodel(o, 0, h));
    }
  };
  if (S.ntw) {
    small(S.om, S.nb, D.Gom);
    for (int q = 0; q < 2; q++) small(S.sd[q].omS, S.nqs, D.GomS[q]);
  }
  return D;
}
static inline void addprod(T &f, const T &u, double un, const T1 &g) {
  double gn = 0;
  for (int j = 0; j <= K; j++) gn += std::fabs(g.c[j]);
  double t = 0;
  for (int i = 0; i < NC; i++)
    if (IN.e[i][0] == 0) {
      double x = u.c[i];
      if (x == 0) continue;
      int m = K - IN.dg[i];
      for (int j = 0; j <= m; j++) f.c[IN.id[j][IN.e[i][1]][IN.e[i][2]]] += g.c[j] * x;
      for (int j = m + 1; j <= K; j++) t += std::fabs(g.c[j] * x);
    }
  f.r = (f.r + t + g.r * (un + u.r) + gn * u.r) * GR + 200 * UR * (gn * un);
} // rounding of up to 60 additions is covered by 200*UR (see check in report)
// Legendre L_k(2x-1) and derivatives 0..D as models of the model x
static void legM(int n, const T &x, int D, std::vector<std::vector<T>> &t) {
  t.assign(D + 1, std::vector<T>(n, T(0.0)));
  T y = 2.0 * x - T(1.0);
  t[0][0] = T(1.0);
  if (n > 1) {
    t[0][1] = y;
    if (D > 0) t[1][1] = T(2.0);
  }
  for (int k = 1; k + 1 < n; k++)
    for (int d = 0; d <= D && d <= k + 1; d++) {
      T s = y * t[d][k];
      if (d > 0) s = s + scale(2.0 * d, t[d - 1][k]);
      t[d][k + 1] = (scale(2.0 * k + 1, s) - scale(k, t[d][k - 1])) * TM(inv(I(k + 1.0)));
    }
}
static const int EO[10][2] = {{0, 0}, {1, 0}, {0, 1}, {2, 0}, {1, 1}, {0, 2}, {3, 0}, {2, 1}, {1, 2}, {0, 3}};
static void embjets(const TimeData &D, int side, const T &c, T e[4][10]) {
  int nq = S.sd[side].nq;
  std::vector<std::vector<T>> L;
  legM(nq, c, 3, L);
  for (int o = 0; o < 10; o++) {
    int to = EO[o][0], qo = EO[o][1];
    for (int i = 0; i < 4; i++) {
      T f(0.0);
      for (int al = 0; al < nq; al++) addprod(f, L[qo][al], L[qo][al].norm(), D.GE[side][(i * nq + al) * 4 + to]);
      e[i][o] = f;
    }
  }
}
template <class C> struct J2 {
  C c[6];
  J2() {}
  J2(double x) {
    c[0] = C(x);
    for (int i = 1; i < 6; i++) c[i] = C(0.0);
  }
}; // value,1,2,11,12,22
#define OJ template <class C> static
OJ J2<C> operator+(const J2<C> &a, const J2<C> &b) {
  J2<C> r;
  for (int i = 0; i < 6; i++) r.c[i] = a.c[i] + b.c[i];
  return r;
}
OJ J2<C> operator-(const J2<C> &a, const J2<C> &b) {
  J2<C> r;
  for (int i = 0; i < 6; i++) r.c[i] = a.c[i] - b.c[i];
  return r;
}
OJ J2<C> operator*(double s, const J2<C> &b) {
  J2<C> r;
  for (int i = 0; i < 6; i++) r.c[i] = scale(s, b.c[i]);
  return r;
}
OJ J2<C> operator*(const J2<C> &a, const J2<C> &b) {
  J2<C> r;
  r.c[0] = a.c[0] * b.c[0];
  r.c[1] = a.c[1] * b.c[0] + a.c[0] * b.c[1];
  r.c[2] = a.c[2] * b.c[0] + a.c[0] * b.c[2];
  r.c[3] = a.c[3] * b.c[0] + scale(2.0, a.c[1] * b.c[1]) + a.c[0] * b.c[3];
  r.c[4] = a.c[4] * b.c[0] + a.c[1] * b.c[2] + a.c[2] * b.c[1] + a.c[0] * b.c[4];
  r.c[5] = a.c[5] * b.c[0] + scale(2.0, a.c[2] * b.c[2]) + a.c[0] * b.c[5];
  return r;
}
OJ J2<C> inv(const J2<C> &a) {
  C i = inv(a.c[0]);
  C f1 = -(i * i), f2 = scale(2.0, i * i * i);
  J2<C> r;
  r.c[0] = i;
  r.c[1] = f1 * a.c[1];
  r.c[2] = f1 * a.c[2];
  r.c[3] = f2 * (a.c[1] * a.c[1]) + f1 * a.c[3];
  r.c[4] = f2 * (a.c[1] * a.c[2]) + f1 * a.c[4];
  r.c[5] = f2 * (a.c[2] * a.c[2]) + f1 * a.c[5];
  return r;
}
typedef J2<T> B;
// induced metric of the embedded sphere, jets in (tau,c), c=cos^2(theta): components A,Bm,C,D,E',Hm of CONDITIONS.md, Section 1 ; w=2Mr/Sigma
static void basefn(double a, double M, const T e[4][10], const T &q, B out[6], T *Yo, T *Zo, T *jac) {
  auto j = [&](int f, const int *k) {
    B r;
    for (int i = 0; i < 6; i++) r.c[i] = e[f][k[i]];
    return r;
  };
  static const int k0[6] = {0, 1, 2, 3, 4, 5}, kt[6] = {1, 3, 4, 6, 7, 8}, kq[6] = {2, 4, 5, 7, 8, 9};
  B R = j(0, k0), Rt = j(0, kt), Rq = j(0, kq), Vt = j(1, kt), Vq = j(1, kq), m = j(2, k0), mt = j(2, kt), mq = j(2, kq), Ft = j(3, kt), Fq = j(3, kq), Q(0.0),
    O(1.0);
  Q.c[0] = q;
  Q.c[2] = T(1.0);
  B s2 = O - Q, Qm = Q * m;
  B a2(0.0);
  a2.c[0] = T(I(a) * I(a));
  B Y = O - 2.0 * Qm - s2 * (Qm * m), Z = O + s2 * m - 2.0 * Qm + 2.0 * (Q * (s2 * mq)), ze = m + 2.0 * (Q * mq) + Qm * m, s2Y = s2 * Y, R2 = a2 + R * R,
    Sg = R2 - a2 * s2Y, iS = inv(Sg), iY = inv(Y), w = (2.0 * M) * (R * iS), K3 = Y * (R2 + a2 * (w * s2Y));
  // dv=Vt dt-2Vq dw, dr=.., dphi_K=dphi+Ft dt-2Fq dw, dw=sin cos dtheta;  g = -dv^2+2dv dr + w (dv-a sin^2 dphi)^2 + Sg dth^2 + sin^2((r^2+a^2) dphi^2 - 2a dr dphi) ; l=dv-a s2Y dphi : l_t, l_w, l_phi/s2
  B lt = Vt - a * (s2Y * Ft), lw = (-2.0) * (Vq - a * (s2Y * Fq)), lp = (-a) * Y;
  B A = w * (lt * lt) - Vt * Vt + 2.0 * (Vt * Rt) + s2Y * (R2 * (Ft * Ft) - (2 * a) * (Rt * Ft)) + Sg * (s2 * (Q * (mt * mt))) * iY;
  B Hw = w * (lt * lw) + 2.0 * (Vt * Vq) - 2.0 * (Vt * Rq + Rt * Vq) + s2Y * ((-2.0) * (R2 * (Ft * Fq)) + (2 * a) * (Rt * Fq + Rq * Ft)) - Sg * (Z * mt) * iY;
  B C = w * (lt * lp) + Y * (R2 * Ft - a * Rt), L = w * (lw * lp) + Y * ((2 * a) * Rq - 2.0 * (R2 * Fq));
  B br = w * (lw * lw) - 4.0 * (Vq * Vq) + 8.0 * (Vq * Rq) + s2Y * (4.0 * (R2 * (Fq * Fq)) - (8 * a) * (Rq * Fq));
  B X = (R2 * (ze * (Z + Y))) * iY - a2 * (Z * Z) - a2 * (w * (Y * Y)); // (Sg Z^2/Y - D)/s2
  out[0] = A;
  out[1] = Hw;
  out[2] = C;
  out[3] = K3;
  out[4] = K3 + X + Q * br;
  out[5] = L;
  if (Yo) {
    *Yo = Y.c[0];
    *Zo = Z.c[0];
    *jac = e[1][1] * Z.c[0] + T(-2.0) * ((T(1.0) - q) * (q * (e[1][2] * e[2][1])));
  }
} // jac = V_t Z - 2 q(1-q) V_q m_t
// ---- the ten functions A,B1,B2,C,D,E,F,G,H,I of the metric with jets 1,t,s,q,tt,ts,tq,ss,sq,qq (s=x^2+y^2, q=z^2)
static const int BUB[10] = {1, 1, 0, 1, 1, 1, 0, 0, 1, 0}, BK[6] = {0, 1, 3, 4, 5, 8};
static const int SP[10][3] = {{0, 0, 0}, {1, 0, 0}, {0, 1, 0}, {0, 0, 1}, {2, 0, 0},
                              {1, 1, 0}, {1, 0, 1}, {0, 2, 0}, {0, 1, 1}, {0, 0, 2}}; // jets 1,t,u,c,tt,tu,tc,uu,uc,cc
static const int so[6][2] = {{0, 0}, {1, 0}, {0, 1}, {2, 0}, {1, 1}, {0, 2}};
struct Pos {
  T u, X, rho, ir, sn, cs, c, x, z;
}; // u and X are models; rho=rb+(1-rb)u, x=rho sn, z=rho cs, c=cs^2
static Pos position(const T &u, const T &X) {
  Pos p;
  p.u = u;
  p.X = X;
  p.rho = T(I(S.rb)) + T(I(1.0) - I(S.rb)) * u;
  p.ir = inv(p.rho);
  T iw = inv(T(1.0) + X * X);
  p.sn = 2.0 * (X * iw);
  p.cs = 2.0 * iw - T(1.0);
  p.c = p.cs * p.cs;
  p.x = p.rho * p.sn;
  p.z = p.rho * p.cs;
  return p;
}
struct Space {
  std::vector<T> U[6], Ub[6];
  std::vector<double> nU[6], nb[6];
}; // L_i(u)L_j(c) and 4u(1-u)L_i(u)L_j(c) with derivatives so[] in (u,c)
static void space(Space &P, const T &u, const T &c) {
  std::vector<std::vector<T>> lu, lc;
  legM(S.nr + 1, u, 2, lu);
  legM(S.nc + 1, c, 2, lc);
  T b0 = 4.0 * (u * (T(1.0) - u)), b1 = T(4.0) - 8.0 * u;
  int n = S.nr + 1;
  std::vector<T> f[3];
  for (int d = 0; d < 3; d++) f[d].resize(n);
  for (int i = 0; i < n; i++) {
    f[0][i] = b0 * lu[0][i];
    f[1][i] = b1 * lu[0][i] + b0 * lu[1][i];
    f[2][i] = 2.0 * (b1 * lu[1][i]) - 8.0 * lu[0][i] + b0 * lu[2][i];
  }
  for (int o = 0; o < 6; o++) {
    P.U[o].resize(S.nb);
    P.Ub[o].resize(S.nb);
    P.nU[o].resize(S.nb);
    P.nb[o].resize(S.nb);
    for (int b = 0; b < S.nb; b++) {
      int i = S.ij[2 * b], j = S.ij[2 * b + 1];
      P.U[o][b] = lu[so[o][0]][i] * lc[so[o][1]][j];
      P.Ub[o][b] = f[so[o][0]][i] * lc[so[o][1]][j];
      P.nU[o][b] = P.U[o][b].norm();
      P.nb[o][b] = P.Ub[o][b].norm();
    }
  }
}
typedef J3<T> U; // second order jets in three variables
static void fields(const TimeData &D, const Space &P, const Pos &p, const T eo[4][10], const T ei[4][10], T F[10][10], T *Y, T *Z, T *jac) {
  static thread_local U H[10], W[10];
  for (int k = 0; k < 10; k++)
    for (int j = 0; j < 10; j++) {
      int o = 0;
      while (so[o][0] != SP[j][1] || so[o][1] != SP[j][2]) o++;
      const std::vector<T> &u = BUB[k] ? P.Ub[o] : P.U[o];
      const std::vector<double> &nu = BUB[k] ? P.nb[o] : P.nU[o];
      T f(0.0);
      for (int b = 0; b < S.nb; b++) addprod(f, u[b], nu[b], D.G[(k * S.nb + b) * 3 + SP[j][0]]);
      H[k].c[j] = f;
    }
  for (int sd = 0; sd < 2; sd++) {
    B b[6];
    basefn(S.sd[sd].a, S.sd[sd].M, sd ? ei : eo, p.c, b, Y ? Y + sd : nullptr, Z ? Z + sd : nullptr, jac ? jac + sd : nullptr);
    T w = sd ? T(1.0) - p.u : p.u;
    double g = sd ? -1.0 : 1.0; // weights u (outer) and 1-u (inner)
    for (int i = 0; i < 6; i++) {
      U &h = H[BK[i]];
      const T *c = b[i].c;
      h.c[0] = h.c[0] + w * c[0];
      h.c[1] = h.c[1] + w * c[1];
      h.c[2] = h.c[2] + g * c[0];
      h.c[3] = h.c[3] + w * c[2];
      h.c[4] = h.c[4] + w * c[3];
      h.c[5] = h.c[5] + g * c[1];
      h.c[6] = h.c[6] + w * c[4];
      h.c[8] = h.c[8] + g * c[2];
      h.c[9] = h.c[9] + w * c[5];
    }
  }
  T l(I(1.0) - I(S.rb)), i2 = p.ir * p.ir, i3 = i2 * p.ir;
  U v(0.0), v2, c(0.0);
  v.c[0] = i2;
  v.c[2] = (-2.0) * (l * i3);
  v.c[7] = 6.0 * ((l * l) * (i2 * i2));
  v2 = v * v;
  c.c[0] = p.c;
  c.c[3] = T(1.0); // v=1/rho^2, c=q/rho^2
  U Dc = H[4] * v;
  W[0] = H[0];
  W[1] = 0.5 * ((H[1] + H[2]) * v);
  W[2] = 0.5 * ((H[2] - H[1]) * v);
  W[3] = H[3] * v;
  W[4] = Dc;
  U f = H[6] - Dc, g = H[7] - Dc;
  W[6] = f * v;
  W[7] = g * v;
  W[5] = H[5] * v + c * (2.0 * g - f);
  W[8] = 0.5 * ((H[8] + H[9]) * v2);
  W[9] = 0.5 * ((H[9] - H[8]) * v2);
  // chain rule (tau,u,c) -> (tau,s,q): u'=1/(2 rho l), u''=-1/(4 rho^3 l) with respect to s+q ; c=q/(s+q)
  T il = inv(l), u1 = 0.5 * (p.ir * il), u2 = (-0.25) * (i3 * il), cs = -(p.c * i2), cq = (T(1.0) - p.c) * i2, i4 = i2 * i2, css = 2.0 * (p.c * i4),
    csq = (2.0 * p.c - T(1.0)) * i4, cqq = 2.0 * ((p.c - T(1.0)) * i4), u11 = u1 * u1;
  for (int k = 0; k < 10; k++) {
    const T *h = W[k].c;
    T *o = F[k];
    o[0] = h[0];
    o[1] = h[1];
    o[2] = h[2] * u1 + h[3] * cs;
    o[3] = h[2] * u1 + h[3] * cq;
    o[4] = h[4];
    o[5] = h[5] * u1 + h[6] * cs;
    o[6] = h[5] * u1 + h[6] * cq;
    T r = h[7] * u11 + h[2] * u2, hu = h[8] * u1;
    o[7] = r + 2.0 * (hu * cs) + h[9] * (cs * cs) + h[3] * css;
    o[8] = r + hu * (cs + cq) + h[9] * (cs * cq) + h[3] * csq;
    o[9] = r + 2.0 * (hu * cq) + h[9] * (cq * cq) + h[3] * cqq;
  }
}
// metric, inverse, Ricci tensor, constant frame
template <class C> static void metric(const T F[10][10], const T &x, const T &z, T g[4][4], T dg[4][4][4], C *dd) {
  bool second = dd != nullptr;
  const T O(1.0), N(0.0);
  const T cx[4] = {O, x, N, z};
  T v[10], d[10][4];
  static thread_local T h[10][4][4];
  T x2 = 2.0 * x, z2 = 2.0 * z;
  for (int f = 0; f < 10; f++) {
    const T *J = F[f];
    v[f] = J[0];
    d[f][0] = J[1];
    d[f][1] = x2 * J[2];
    d[f][2] = N;
    d[f][3] = z2 * J[3];
    if (second) {
      for (int a = 0; a < 4; a++)
        for (int b = 0; b < 4; b++) h[f][a][b] = N;
      h[f][0][0] = J[4];
      h[f][0][1] = x2 * J[5];
      h[f][0][3] = z2 * J[6];
      h[f][1][1] = 2.0 * J[2] + x2 * x2 * J[7];
      h[f][1][3] = x2 * z2 * J[8];
      h[f][2][2] = 2.0 * J[2];
      h[f][3][3] = 2.0 * J[3] + z2 * z2 * J[9];
    }
  }
  struct Tm {
    int f, i, j;
    double w;
    int m1, m2;
  };
  static const Tm t[] = {{0, 0, 0, 1, 0, 0}, {1, 0, 1, 1, 1, 0}, {3, 0, 1, -1, 2, 0}, {1, 0, 2, 1, 2, 0},  {3, 0, 2, 1, 1, 0},
                         {2, 0, 3, 1, 3, 0}, {4, 1, 1, 1, 0, 0}, {6, 1, 1, 1, 1, 1},  {8, 1, 1, -2, 1, 2}, {4, 2, 2, 1, 0, 0},
                         {6, 2, 2, 1, 2, 2}, {8, 2, 2, 2, 1, 2}, {6, 1, 2, 1, 1, 2},  {8, 1, 2, 1, 1, 1},  {8, 1, 2, -1, 2, 2},
                         {5, 3, 3, 1, 0, 0}, {7, 1, 3, 1, 1, 3}, {9, 1, 3, -1, 2, 3}, {7, 2, 3, 1, 2, 3},  {9, 2, 3, 1, 1, 3}};
  for (int i = 0; i < 4; i++)
    for (int j = 0; j < 4; j++) {
      g[i][j] = N;
      for (int a = 0; a < 4; a++) {
        dg[a][i][j] = N;
        if (second)
          for (int b = 0; b < 4; b++) (*dd)[a][b][i][j] = N;
      }
    }
  for (const Tm &u : t) {
    T mv = u.m1 == 0 && u.m2 == 0 ? O : cx[u.m1] * cx[u.m2], md[4] = {N, N, N, N};
    if (u.m1) md[u.m1] = md[u.m1] + cx[u.m2];
    if (u.m2) md[u.m2] = md[u.m2] + cx[u.m1];
    int i = u.i, j = u.j, f = u.f;
    bool has = u.m1 || u.m2;
    g[i][j] = g[i][j] + u.w * (mv * v[f]);
    for (int a = 0; a < 4; a++) {
      dg[a][i][j] = dg[a][i][j] + u.w * (mv * d[f][a] + (has ? md[a] * v[f] : N));
      if (second)
        for (int b = a; b < 4; b++) {
          T r = mv * h[f][a][b];
          if (has) {
            r = r + md[a] * d[f][b] + md[b] * d[f][a];
            if (u.m1 && u.m2) {
              double c = (u.m1 == a && u.m2 == b) + (u.m1 == b && u.m2 == a);
              if (c) r = r + c * v[f];
            }
          }
          (*dd)[a][b][i][j] = (*dd)[a][b][i][j] + u.w * r;
        }
    }
  }
  for (int i = 0; i < 4; i++)
    for (int j = 0; j < i; j++) {
      g[i][j] = g[j][i];
      for (int a = 0; a < 4; a++) dg[a][i][j] = dg[a][j][i];
    }
  if (second) {
    for (int i = 0; i < 4; i++)
      for (int j = 0; j < 4; j++)
        for (int a = 0; a < 4; a++)
          for (int b = 0; b < 4; b++) {
            int p = std::min(i, j), q = std::max(i, j), c = std::min(a, b), e = std::max(a, b);
            if (p != i || c != a) (*dd)[a][b][i][j] = (*dd)[c][e][p][q];
          }
  }
}
static void inverse(const T g[4][4], T gi[4][4], T &det) {
  T s0 = g[0][0] * g[1][1] - g[1][0] * g[0][1], s1 = g[0][0] * g[1][2] - g[1][0] * g[0][2], s2 = g[0][0] * g[1][3] - g[1][0] * g[0][3],
    s3 = g[0][1] * g[1][2] - g[1][1] * g[0][2], s4 = g[0][1] * g[1][3] - g[1][1] * g[0][3], s5 = g[0][2] * g[1][3] - g[1][2] * g[0][3];
  T c5 = g[2][2] * g[3][3] - g[3][2] * g[2][3], c4 = g[2][1] * g[3][3] - g[3][1] * g[2][3], c3 = g[2][1] * g[3][2] - g[3][1] * g[2][2],
    c2 = g[2][0] * g[3][3] - g[3][0] * g[2][3], c1 = g[2][0] * g[3][2] - g[3][0] * g[2][2], c0 = g[2][0] * g[3][1] - g[3][0] * g[2][1];
  det = s0 * c5 - s1 * c4 + s2 * c3 + s3 * c2 - s4 * c1 + s5 * c0;
  T id = inv(det);
  gi[0][0] = (g[1][1] * c5 - g[1][2] * c4 + g[1][3] * c3) * id;
  gi[0][1] = (g[0][2] * c4 - g[0][1] * c5 - g[0][3] * c3) * id;
  gi[0][2] = (g[3][1] * s5 - g[3][2] * s4 + g[3][3] * s3) * id;
  gi[0][3] = (g[2][2] * s4 - g[2][1] * s5 - g[2][3] * s3) * id;
  gi[1][1] = (g[0][0] * c5 - g[0][2] * c2 + g[0][3] * c1) * id;
  gi[1][2] = (g[3][2] * s2 - g[3][0] * s5 - g[3][3] * s1) * id;
  gi[1][3] = (g[2][0] * s5 - g[2][2] * s2 + g[2][3] * s1) * id;
  gi[2][2] = (g[3][0] * s4 - g[3][1] * s2 + g[3][3] * s0) * id;
  gi[2][3] = (g[2][1] * s2 - g[2][0] * s4 - g[2][3] * s0) * id;
  gi[3][3] = (g[2][0] * s3 - g[2][1] * s1 + g[2][2] * s0) * id;
  for (int i = 0; i < 4; i++)
    for (int j = 0; j < i; j++) gi[i][j] = gi[j][i];
}
typedef T D4[4][4][4];
// Ricci via R_{bd}= g^{ac}R_{abcd}
static void ricci(const T g[4][4], const T gi[4][4], const T dg[4][4][4], const D4 *dd, T Ric[4][4]) {
  static thread_local T Gl[4][4][4], Gu[4][4][4], Rm[6][6];
  for (int a = 0; a < 4; a++)
    for (int b = 0; b < 4; b++)
      for (int c = b; c < 4; c++) {
        Gl[a][b][c] = 0.5 * (dg[b][a][c] + dg[c][a][b] - dg[a][b][c]);
        Gl[a][c][b] = Gl[a][b][c];
      }
  for (int a = 0; a < 4; a++)
    for (int b = 0; b < 4; b++)
      for (int c = b; c < 4; c++) {
        T s = gi[a][0] * Gl[0][b][c];
        for (int d = 1; d < 4; d++) s = s + gi[a][d] * Gl[d][b][c];
        Gu[a][b][c] = s;
        Gu[a][c][b] = s;
      }
  static const int P[6][2] = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}}, ix[4][4] = {{-1, 0, 1, 2}, {0, -1, 3, 4}, {1, 3, -1, 5}, {2, 4, 5, -1}};
  for (int p = 0; p < 6; p++)
    for (int q = p; q < 6; q++) {
      int a = P[p][0], b = P[p][1], c = P[q][0], d = P[q][1];
      T s = 0.5 * (dd[b][c][a][d] + dd[a][d][b][c] - dd[a][c][b][d] - dd[b][d][a][c]);
      for (int e = 0; e < 4; e++) s = s + Gl[e][b][c] * Gu[e][a][d] - Gl[e][b][d] * Gu[e][a][c];
      Rm[p][q] = s;
      Rm[q][p] = s;
    }
  for (int b = 0; b < 4; b++)
    for (int d = b; d < 4; d++) {
      T s(0.0);
      for (int a = 0; a < 4; a++)
        for (int c = 0; c < 4; c++) {
          if (a == b || c == d) continue;
          T u = gi[a][c] * Rm[ix[a][b]][ix[c][d]];
          s = ((a > b) != (c > d)) ? s - u : s + u;
        }
      Ric[b][d] = s;
      Ric[d][b] = s;
    }
}
// ---- interior in a constant frame y (d/dy^a = Fr[a][i] d/dx^i, approximately orthonormal at the centre)
static bool frame4(const T g[4][4], double Fr[4][4]) {
  double G[4][4];
  for (int i = 0; i < 4; i++)
    for (int j = 0; j < 4; j++) G[i][j] = g[i][j].c[0];
  for (int i = 0; i < 4; i++) {
    double v[4] = {0, 0, 0, 0};
    v[i] = 1;
    for (int k = 0; k < i; k++) {
      double c = 0;
      for (int a = 0; a < 4; a++) c += G[i][a] * Fr[k][a];
      c *= (k == 0 ? -1 : 1);
      for (int a = 0; a < 4; a++) v[a] -= c * Fr[k][a];
    }
    double n = 0;
    for (int a = 0; a < 4; a++)
      for (int b = 0; b < 4; b++) n += G[a][b] * v[a] * v[b];
    if (i == 0) n = -n;
    if (!(n > 0)) return false;
    n = 1 / std::sqrt(n);
    for (int a = 0; a < 4; a++) Fr[i][a] = n * v[a];
  }
  return true;
}
static T lin(const double *c, const T *const *v, int n) {
  T o(0.0);
  double s = 0;
  for (int j = 0; j < n; j++)
    if (c[j] != 0) {
      const T &w = *v[j];
      double k = c[j];
      for (int i = 0; i < NC; i++) {
        o.c[i] += k * w.c[i];
        s += std::fabs(k * w.c[i]);
      }
      o.r += std::fabs(k) * w.r;
    }
  o.r = (o.r + (n + 2) * UR * s) * GR;
  return o;
}
static void toframe(const double Fr[4][4], T g[4][4], T dg[4][4][4], T dd[4][4][4][4]) {
  static thread_local T t[4][4][4][4];
  const T *p[4];
  auto sym2 = [&](T m[4][4]) {
    T u[4][4];
    for (int a = 0; a < 4; a++)
      for (int j = 0; j < 4; j++) {
        for (int i = 0; i < 4; i++) p[i] = &m[i][j];
        u[a][j] = lin(Fr[a], p, a + 1);
      }
    for (int a = 0; a < 4; a++)
      for (int b = a; b < 4; b++) {
        for (int i = 0; i < 4; i++) p[i] = &u[a][i];
        m[a][b] = lin(Fr[b], p, b + 1);
        if (a != b) m[b][a] = m[a][b];
      }
  };
  sym2(g);
  for (int c = 0; c < 4; c++) sym2(dg[c]);
  {
    static thread_local T u[4][4][4];
    for (int a = 0; a < 4; a++)
      for (int b = a; b < 4; b++)
        for (int c = 0; c < 4; c++) {
          for (int i = 0; i < 4; i++) p[i] = &dg[i][a][b];
          u[c][a][b] = lin(Fr[c], p, c + 1);
        }
    for (int c = 0; c < 4; c++)
      for (int a = 0; a < 4; a++)
        for (int b = a; b < 4; b++) dg[c][a][b] = dg[c][b][a] = u[c][a][b];
  }
  for (int c = 0; c < 4; c++)
    for (int d = c; d < 4; d++) sym2(dd[c][d]);
  for (int a = 0; a < 4; a++)
    for (int b = a; b < 4; b++) {
      T m[4][4];
      for (int c = 0; c < 4; c++)
        for (int d = c; d < 4; d++) m[c][d] = m[d][c] = dd[c][d][a][b];
      sym2(m);
      for (int c = 0; c < 4; c++)
        for (int d = c; d < 4; d++) dd[c][d][a][b] = dd[d][c][a][b] = dd[c][d][b][a] = dd[d][c][b][a] = m[c][d];
    }
  (void)t;
}
static I det_tri(const double Fr[4][4]) { return I(Fr[0][0]) * I(Fr[1][1]) * I(Fr[2][2]) * I(Fr[3][3]); } // Fr is lower triangular
// out[0..14] = sym 5x5 [[G_ab,j_a],[j_b,n(-g)]] in the frame Fr (j = 8 pi sqrt(-g) J lowered, n = 8 pi n = R), [15] |j|^2-(-g)n^2, [16] -g, [17] -g_tautau, [18] -8 pi sqrt(-g) g(J,d_tau), [19] n, [20..25] metric of tau=const (3x3)
static const int NI = 26;
static bool interior(const TimeData &D, const Pos &p, T *out, double Fro[4][4]) {
  static thread_local T F[10][10], g[4][4], dg[4][4][4], gi[4][4], Ric[4][4];
  static thread_local T dd[4][4][4][4];
  double Fr[4][4];
  T eo[4][10], ei[4][10];
  Space P;
  space(P, p.u, p.c);
  embjets(D, 0, p.c, eo);
  embjets(D, 1, p.c, ei);
  fields(D, P, p, eo, ei, F, nullptr, nullptr, nullptr);
  metric(F, p.x, p.z, g, dg, &dd);
  if (!frame4(g, Fr)) return false;
  if (Fro) std::memcpy(Fro, Fr, sizeof Fr);
  T j0(0.0), om(0.0);
  for (int b = 0; b < S.nb; b++) {
    j0 = j0 + scale(S.nu[b], P.U[0][b]);
    if (S.ntw) addprod(om, P.U[0][b], P.nU[0][b], D.Gom[b]);
  }
  T j2 = p.x * om, jx[4];
  for (int a = 0; a < 4; a++) jx[a] = g[a][0] * j0 + g[a][2] * j2; // lower index, x coordinates
  int o = 20;
  for (int i = 1; i < 4; i++)
    for (int j = i; j < 4; j++) out[o++] = g[i][j];
  T jj = jx[0] * j0 + jx[2] * j2, g00 = g[0][0];
  toframe(Fr, g, dg, dd);
  T det;
  inverse(g, gi, det);
  ricci(g, gi, dg, dd, Ric);
  T R(0.0);
  for (int a = 0; a < 4; a++)
    for (int b = a; b < 4; b++) R = R + (a == b ? 1.0 : 2.0) * (gi[a][b] * Ric[a][b]);
  T dF(det_tri(Fr)), jl[4];
  for (int a = 0; a < 4; a++) {
    const T *q[4] = {jx, jx + 1, jx + 2, jx + 3};
    jl[a] = dF * lin(Fr[a], q, a + 1);
  }
  jj = dF * dF * jj;
  T mg = -det;
  o = 0;
  for (int a = 0; a < 4; a++) {
    for (int b = a; b < 4; b++) out[o++] = Ric[a][b] - 0.5 * (R * g[a][b]);
    out[o++] = jl[a];
  }
  out[o++] = R * mg;
  out[o++] = -jj - mg * (R * R);
  out[o++] = mg;
  out[o++] = -g00;
  out[o++] = -jx[0];
  out[o++] = R;
  return true;
}
// first and second fundamental form of an embedded 3-surface
static void second_form(const T g[4][4], const T dg[4][4][4], const U m[4], T h[3][3], T K[3][3], double sgn) {
  T X[3][4];
  for (int a = 0; a < 3; a++)
    for (int k = 0; k < 4; k++) X[a][k] = m[k].c[1 + a];
  for (int a = 0; a < 3; a++)
    for (int b = a; b < 3; b++) {
      T s(0.0);
      for (int k = 0; k < 4; k++)
        for (int l = 0; l < 4; l++) s = s + g[k][l] * (X[a][k] * X[b][l]);
      h[a][b] = h[b][a] = s;
    }
  T N[4], gi[4][4], det;
  for (int k = 0; k < 4; k++) {
    int i[3], o = 0;
    for (int l = 0; l < 4; l++)
      if (l != k) i[o++] = l;
    T d = X[0][i[0]] * (X[1][i[1]] * X[2][i[2]] - X[1][i[2]] * X[2][i[1]]) - X[0][i[1]] * (X[1][i[0]] * X[2][i[2]] - X[1][i[2]] * X[2][i[0]]) +
          X[0][i[2]] * (X[1][i[0]] * X[2][i[1]] - X[1][i[1]] * X[2][i[0]]);
    N[k] = (k % 2 ? -1.0 : 1.0) * sgn * d;
  }
  inverse(g, gi, det);
  T n2(0.0), Nu[4];
  for (int a = 0; a < 4; a++) {
    T s(0.0);
    for (int b = 0; b < 4; b++) s = s + gi[a][b] * N[b];
    Nu[a] = s;
    n2 = n2 + s * N[a];
  }
  T in = inv(sqrt(n2));
  T C[4][4];
  for (int b = 0; b < 4; b++)
    for (int c = b; c < 4; c++) {
      T s(0.0);
      for (int a = 0; a < 4; a++) s = s + Nu[a] * (0.5 * (dg[b][a][c] + dg[c][a][b] - dg[a][b][c]));
      C[b][c] = C[c][b] = s;
    }
  for (int a = 0; a < 3; a++)
    for (int b = a; b < 3; b++) {
      T s(0.0);
      for (int k = 0; k < 4; k++) {
        s = s + N[k] * m[k].c[IX[a][b]];
        for (int l = 0; l < 4; l++) s = s + C[k][l] * (X[a][k] * X[b][l]);
      }
      K[a][b] = K[b][a] = -(in * s);
    }
}
// surface side sd: [0..9] sym 4x4 [[S_ab,j_a],[j_b,n(-h)]] (8 pi S, 8 pi sqrt(-h) j, chart (tau,X,Y) at Y=0), [10] -h(j,j)-(-h)n^2, [11] n, [12] -S.K+, [13] Y, [14] Z, [15] jac, [16] r, [17] (V-r)_tau, [18] -h_tautau, [19] -j_tau, [20..25] h- - h+
static const int NS = 26;
static void surface(const TimeData &D, int sd, const T &Xb, T *out) {
  const Side &Q = S.sd[sd];
  double a = Q.a, sg = sd ? 1.0 : -1.0;
  U X(0.0), Y(0.0);
  X.c[0] = Xb;
  X.c[2] = T(1.0);
  Y.c[3] = T(1.0);
  U w = 2.0 * inv(1.0 + X * X + Y * Y), nx = X * w, ny = Y * w, nz = w - U(1.0), q = nz * nz;
  static thread_local T F[10][10];
  T Yk[2], Zk[2], jac[2], eo[4][10], ei[4][10];
  Pos p = position(T(sd ? 0.0 : 1.0), Xb);
  embjets(D, 0, p.c, eo);
  embjets(D, 1, p.c, ei);
  const T(*e)[10] = sd ? ei : eo;
  Space Sp;
  space(Sp, p.u, p.c);
  fields(D, Sp, p, eo, ei, F, Yk, Zk, jac);
  T g[4][4];
  static thread_local T dg[4][4][4];
  metric<T[4][4][4][4]>(F, p.x, p.z, g, dg, nullptr);
  U ta(0.0);
  ta.c[1] = T(1.0);
  U mi[4] = {ta, Q.rho * nx, Q.rho * ny, Q.rho * nz};
  T hm[3][3], Km[3][3], hp[3][3], Kp[3][3];
  second_form(g, dg, mi, hm, Km, sg); // unit normal from the body into the vacuum: outwards for sd=0, inwards for sd=1
  auto cmp = [&](int f) {
    U r;
    const T *u = e[f];
    r.c[0] = u[0];
    for (int i = 0; i < 3; i++) r.c[1 + i] = u[2] * q.c[1 + i];
    r.c[1] = r.c[1] + u[1];
    for (int i = 0; i < 3; i++)
      for (int k = i; k < 3; k++) r.c[IX[i][k]] = u[5] * (q.c[1 + i] * q.c[1 + k]) + u[2] * q.c[IX[i][k]];
    r.c[4] = r.c[4] + u[3] + 2.0 * (u[4] * q.c[1]);
    r.c[5] = r.c[5] + u[4] * q.c[2];
    r.c[6] = r.c[6] + u[4] * q.c[3];
    return r;
  };
  U R = cmp(0), V = cmp(1), m = cmp(2), P = cmp(3), O(1.0), qm = q * m;
  U Yq = O - 2.0 * qm - (O - q) * (qm * m), up_ = sqrt(Yq);
  U cs(1.0), sn(0.0);
  for (int i = 0; i < 3; i++) {
    sn.c[1 + i] = P.c[1 + i];
    for (int k = i; k < 3; k++) {
      cs.c[IX[i][k]] = -(P.c[1 + i] * P.c[1 + k]);
      sn.c[IX[i][k]] = P.c[IX[i][k]];
    }
  } // cos, sin of Phi minus its value at the point (Kerr is axisymmetric)
  U rx = nx * cs - ny * sn, ry = nx * sn + ny * cs;
  U me[4] = {V - R, up_ * (R * rx - a * ry), up_ * (R * ry + a * rx), R * (nz * (O + (O - q) * m))};
  { // Kerr-Schild: g=eta+H l l, l=(1,(rx+ay)/(r^2+a^2),(ry-ax)/(r^2+a^2),z/r), H=2Mr^3/(r^4+a^2z^2)
    T r = R.c[0];
    T x0 = me[1].c[0], y0 = me[2].c[0], z0 = me[3].c[0], r2 = r * r, asq = T(I(a) * I(a)), ra = asq + r2, W = r2 * r2 + asq * (z0 * z0), iW = inv(W),
      ir = inv(r), ia = inv(ra);
    T dr[4] = {T(0.0), x0 * (r2 * r) * iW, y0 * (r2 * r) * iW, z0 * (r * ra) * iW};
    T H = (2.0 * Q.M) * (r2 * r) * iW, l[4] = {T(1.0), (r * x0 + a * y0) * ia, (r * y0 - a * x0) * ia, z0 * ir}, dH[4], dl[4][4];
    for (int k = 0; k < 4; k++) {
      T dW = 4.0 * (r2 * r) * dr[k];
      if (k == 3) dW = dW + 2.0 * (asq * z0);
      dH[k] = (6.0 * Q.M) * (r2 * dr[k]) * iW - H * (dW * iW);
      dl[k][0] = T(0.0);
      T n1 = dr[k] * x0, n2 = dr[k] * y0;
      if (k == 1) {
        n1 = n1 + r;
        n2 = n2 - T(a);
      }
      if (k == 2) {
        n1 = n1 + T(a);
        n2 = n2 + r;
      }
      T d2 = 2.0 * (r * dr[k]);
      dl[k][1] = (n1 - l[1] * d2) * ia;
      dl[k][2] = (n2 - l[2] * d2) * ia;
      T n3 = k == 3 ? T(1.0) : T(0.0);
      dl[k][3] = (n3 - l[3] * dr[k]) * ir;
    }
    for (int i = 0; i < 4; i++)
      for (int j = 0; j < 4; j++) {
        g[i][j] = H * (l[i] * l[j]) + T(i == j ? (i == 0 ? -1.0 : 1.0) : 0.0);
        for (int k = 0; k < 4; k++) dg[k][i][j] = dH[k] * (l[i] * l[j]) + H * (dl[k][i] * l[j] + l[i] * dl[k][j]);
      }
  }
  second_form(g, dg, me, hp, Kp, sg);
  T hi[3][3],
      dt = hp[0][0] * (hp[1][1] * hp[2][2] - hp[1][2] * hp[1][2]) - hp[0][1] * (hp[0][1] * hp[2][2] - hp[1][2] * hp[0][2]) +
           hp[0][2] * (hp[0][1] * hp[1][2] - hp[1][1] * hp[0][2]),
      id = inv(dt);
  for (int i = 0; i < 3; i++)
    for (int j = 0; j < 3; j++) {
      int i1 = (i + 1) % 3, i2 = (i + 2) % 3, j1 = (j + 1) % 3, j2 = (j + 2) % 3;
      hi[i][j] = (hp[i1][j1] * hp[i2][j2] - hp[i1][j2] * hp[i2][j1]) * id;
    }
  T L[3][3], tr(0.0), Sf[3][3];
  for (int i = 0; i < 3; i++)
    for (int j = 0; j < 3; j++) {
      L[i][j] = Kp[i][j] - Km[i][j];
      tr = tr + hi[i][j] * L[i][j];
    }
  for (int i = 0; i < 3; i++)
    for (int j = 0; j < 3; j++) Sf[i][j] = hp[i][j] * tr - L[i][j];
  T nS = -2.0 * tr; // -tr S = tr L - 3 tr L
  std::vector<std::vector<T>> lq;
  legM(S.nqs, p.c, 0, lq);
  T nu(0.0), om(0.0);
  for (int b = 0; b < S.nqs; b++) {
    nu = nu + scale(Q.nuS[b], lq[0][b]);
    if (S.ntw) addprod(om, lq[0][b], lq[0][b].norm(), D.GomS[sd][b]);
  }
  T w2 = w.c[0] * w.c[0];
  T j[3] = {w2 * nu, T(0.0), w2 * (Xb * om)}, jl[3];
  for (int i = 0; i < 3; i++) jl[i] = hp[i][0] * j[0] + hp[i][2] * j[2]; // density with respect to dtau x (round measure = w^2 dX dY)
  T mh = -dt;
  int o = 0;
  for (int i = 0; i < 3; i++) {
    for (int k = i; k < 3; k++) out[o++] = Sf[i][k];
    out[o++] = jl[i];
  }
  out[o++] = nS * mh;
  out[o++] = -(jl[0] * j[0] + jl[2] * j[2]) - mh * (nS * nS);
  out[o++] = nS;
  T sk(0.0);
  for (int i = 0; i < 3; i++)
    for (int k = 0; k < 3; k++) {
      T u(0.0);
      for (int r = 0; r < 3; r++)
        for (int s = 0; s < 3; s++) u = u + (hi[i][r] * hi[k][s]) * Sf[r][s];
      sk = sk + u * Kp[i][k];
    }
  out[o++] = -sk;
  out[o++] = Yk[sd];
  out[o++] = Zk[sd];
  out[o++] = jac[sd];
  out[o++] = R.c[0];
  out[o++] = e[1][1] - e[0][1];
  out[o++] = -hp[0][0];
  out[o++] = -jl[0];
  for (int i = 0; i < 3; i++)
    for (int k = i; k < 3; k++) out[o++] = hm[i][k] - hp[i][k];
}
// ---- conditions M6 to M16
// logarithm without libm: ln x = k ln 2 + 2 atanh((y-1)/(y+1)), x=2^k y, y in [2/3,4/3]
static I atanh2(I z) {
  I z2 = z * z, s(0.0);
  for (int k = 20; k >= 0; k--) s = s * z2 + inv(I(2.0 * k + 1));
  double q = mag(z2);
  double e = up(ipow(q, 21) / (1 - q) * (1 + 1e-12));
  s = s + I(-e, e);
  return I(2.0) * (z * s);
} // |z|<1 ; tail sum_{k>20} q^k/(2k+1) <= q^21/(1-q)
static I logd(double x) {
  if (!(x > 0) || !std::isfinite(x)) return I(NaN, NaN);
  int k;
  double y = std::frexp(x, &k);
  if (y < 2.0 / 3) {
    y *= 2;
    k--;
  }
  return I((double)k) * atanh2(inv(I(3.0))) + atanh2((I(y) - I(1.0)) * inv(I(y) + I(1.0)));
} // ln 2 = 2 atanh(1/3)
static T log(const T &a) {
  double a0 = a.c[0];
  if (!(a0 > 0)) return nanTM();
  double f = 1 / a0;
  T u = scale(f, a) - T(1.0);
  double rho = (u.norm() + u.r) * GR;
  if (!(rho < 1)) return nanTM();
  double co[KD + 1];
  co[0] = 0;
  for (int k = 1; k <= K; k++) co[k] = (k % 2 ? 1.0 : -1.0) / k;
  double rem = ipow(rho, K + 1) / ((K + 1) * (1 - rho)) * (1 + 1e-12) + 4 * UR * rho;
  T s = series(u, co, rem);
  return s - T(logd(f));
} // ln a = ln(a f)-ln f ; 4 UR rho: rounding of the coefficients 1/k (rho<1)
// constants chosen by hand (CONDITIONS.md, Section 3): rational multiples of m
static struct {
  I vs, ra, rc, vc, v1, va, m;
} CH;
static T vstar(const T &r);
extern "C" int setchoice(const double *z) {
  I m(S.sd[1].M);
  auto f = [&](int k) { return I(z[2 * k]) * m * inv(I(z[2 * k + 1])); };
  CH.m = m;
  CH.vs = f(0);
  CH.ra = f(1);
  CH.rc = f(2);
  CH.vc = f(3);
  CH.v1 = f(4);
  T v = vstar(T(CH.ra));
  double e = v.r;
  CH.va = I(dn(v.c[0] - e), up(v.c[0] + e));
  for (int i = 1; i < NC; i++)
    if (v.c[i] != 0) return 1;
  return std::isfinite(CH.va.l + CH.va.h) ? 0 : 1;
}
static T Ff(const T &s) {
  T s2 = s * s, th(inv(I(3.0)));
  return th * (s2 * s) - 0.5 * s2 + s - log(T(1.0) + s);
} // F(s)=s^3/3-s^2/2+s-ln(1+s)
static T vstar(const T &r) {
  T m(CH.m);
  return T(CH.vs) - 4.0 * (m * (Ff(sqrt(r * inv(2.0 * m))) - Ff(T(1.0))));
}
static T Uf(const T &v, const T &r) {
  T m(CH.m);
  return v - 2.0 * r - 4.0 * (m * log(r * inv(2.0 * m) - T(1.0)));
} // r>2m
// kind 1: spheres rho=const in the slices tau=const of the shell. out[0] rho*(expansion along the outgoing future null normal grad(rho)-al grad(tau)) (M12 s), out[1] s = largest d rho/d tau of causal vectors in span(d_tau,d_rho,d_phi) (M13), out[2] -g^{tau tau}
static bool spheres(const TimeData &D, const Pos &p, T *out) {
  static thread_local T F[10][10], g[4][4], dg[4][4][4], gi[4][4];
  T eo[4][10], ei[4][10];
  Space P;
  space(P, p.u, p.c);
  embjets(D, 0, p.c, eo);
  embjets(D, 1, p.c, ei);
  fields(D, P, p, eo, ei, F, nullptr, nullptr, nullptr);
  metric<T[4][4][4][4]>(F, p.x, p.z, g, dg, nullptr);
  T det;
  inverse(g, gi, det);
  {
    T yy = inv(g[2][2]), ty = g[0][2], ry = g[1][2] * p.sn + g[3][2] * p.cs, tr = g[0][1] * p.sn + g[0][3] * p.cs,
      rr = g[1][1] * (p.sn * p.sn) + 2.0 * (g[1][3] * (p.sn * p.cs)) + g[3][3] * (p.cs * p.cs), a = rr - ry * ry * yy, b = tr - ty * ry * yy,
      c = g[0][0] - ty * ty * yy;
    out[1] = (sqrt(b * b - a * c) - b) * inv(a);
    if (!(a.c[0] > 0)) return false;
  }
  T e[2][4] = {{T(0.0), p.cs, T(0.0), -p.sn}, {T(0.0), T(0.0), T(1.0), T(0.0)}}, gr[4]; // two Euclidean unit vectors tangent to the sphere ; grad rho
  for (int a = 0; a < 4; a++) gr[a] = gi[a][1] * p.sn + gi[a][3] * p.cs;
  T grr = gr[1] * p.sn + gr[3] * p.cs, gtr = gr[0], mt = -gi[0][0], al = (sqrt(gtr * gtr + mt * grr) - gtr) * inv(mt), l[4];
  for (int a = 0; a < 4; a++) l[a] = gr[a] - al * gi[0][a]; // l with upper index
  T s[2][2], h[2][2];
  for (int A = 0; A < 2; A++)
    for (int B = A; B < 2; B++) {
      T q(0.0), hh(0.0);
      for (int i = 1; i < 4; i++)
        for (int j = 1; j < 4; j++) {
          if ((B == 1 && j != 2) || (B == 0 && j == 2) || (A == 1 && i != 2) || (A == 0 && i == 2)) continue;
          T ee = e[A][i] * e[B][j], u(0.0);
          q = q + g[i][j] * ee;
          for (int k = 0; k < 4; k++) u = u + l[k] * (0.5 * (dg[i][k][j] + dg[j][k][i] - dg[k][i][j]));
          hh = hh - u * ee;
        }
      if (A == B) hh = hh + p.ir;
      s[A][B] = s[B][A] = q;
      h[A][B] = h[B][A] = hh;
    } // sum over i,j restricted to the non-zero components
  out[0] = p.rho * ((s[1][1] * h[0][0] - 2.0 * (s[0][1] * h[0][1]) + s[0][0] * h[1][1]) * inv(s[0][0] * s[1][1] - s[0][1] * s[0][1]));
  out[2] = mt;
  return true;
}
// Kerr-Schild metric with mass M and spin a (models) at the point x of the coordinates (t,x,y,z), r given
static void kerrschild(const T &M, const T &a, const T &r, const T x[4], T g[4][4], T dg[4][4][4]) {
  T x0 = x[1], y0 = x[2], z0 = x[3], r2 = r * r, asq = a * a, ra = asq + r2, W = r2 * r2 + asq * (z0 * z0), iW = inv(W), ir = inv(r), ia = inv(ra);
  T dr[4] = {T(0.0), x0 * (r2 * r) * iW, y0 * (r2 * r) * iW, z0 * (r * ra) * iW};
  T H = 2.0 * (M * (r2 * r)) * iW, l[4] = {T(1.0), (r * x0 + a * y0) * ia, (r * y0 - a * x0) * ia, z0 * ir}, dH[4], dl[4][4];
  for (int k = 0; k < 4; k++) {
    T dW = 4.0 * (r2 * r) * dr[k];
    if (k == 3) dW = dW + 2.0 * (asq * z0);
    dH[k] = 6.0 * (M * (r2 * dr[k])) * iW - H * (dW * iW);
    dl[k][0] = T(0.0);
    T n1 = dr[k] * x0, n2 = dr[k] * y0;
    if (k == 1) {
      n1 = n1 + r;
      n2 = n2 - a;
    }
    if (k == 2) {
      n1 = n1 + a;
      n2 = n2 + r;
    }
    T d2 = 2.0 * (r * dr[k]);
    dl[k][1] = (n1 - l[1] * d2) * ia;
    dl[k][2] = (n2 - l[2] * d2) * ia;
    T n3 = k == 3 ? T(1.0) : T(0.0);
    dl[k][3] = (n3 - l[3] * dr[k]) * ir;
  }
  for (int i = 0; i < 4; i++)
    for (int j = 0; j < 4; j++) {
      g[i][j] = H * (l[i] * l[j]) + T(i == j ? (i == 0 ? -1.0 : 1.0) : 0.0);
      for (int k = 0; k < 4; k++) dg[k][i][j] = dH[k] * (l[i] * l[j]) + H * (dl[k][i] * l[j] + l[i] * dl[k][j]);
    }
}
// kind 2 (sd=0, p=e in [0,1]): Kerr outside, M12(o). The sphere r=R/e, v-r=w (R,w=V-R on Sigma_o at time tau, functions of th_K) is, after multiplication of all lengths by e, the sphere r=R, v-r=e w in Kerr(e,ea).
// kind 3, 4 (sd=1, p=e in [0,1]): gap, M12(i). Spheres r=(1-e)R+e rb, v=(1-e)V+e vb in Schwarzschild m, (rb,vb)=(r_a,v_a) for kind 3, (r_c,v_c) for kind 4.
// out[0] expansion along the outgoing future null covector N_rho-al N_t ; [1] -N_t.N_t>0: the slice swept by the spheres is spacelike ; [2] its orientation det>0 ; [3], [4] for kinds 3, 4: R-rb>0, rb-2m>0
static bool cuts(const TimeData &D, int sd, const T &p, const T &Xb, T *out, bool late = false) {
  const Side &Q = S.sd[sd];
  U X(0.0), Y(0.0);
  X.c[0] = Xb;
  X.c[2] = T(1.0);
  Y.c[3] = T(1.0);
  U w = 2.0 * inv(1.0 + X * X + Y * Y), nx = X * w, ny = Y * w, nz = w - U(1.0), q = nz * nz, O(1.0);
  T e[4][10];
  embjets(D, sd, q.c[0], e);
  auto cmp = [&](int f) {
    U r(0.0);
    const T *u = e[f];
    r.c[0] = u[0];
    for (int i = 1; i < 3; i++) r.c[1 + i] = u[2] * q.c[1 + i];
    for (int i = 1; i < 3; i++)
      for (int k = i; k < 3; k++) r.c[IX[i][k]] = u[5] * (q.c[1 + i] * q.c[1 + k]) + u[2] * q.c[IX[i][k]];
    return r;
  };
  U R = cmp(0), V = cmp(1), m = cmp(2), P = cmp(3), qm = q * m, pu(0.0), t, A(0.0), up_ = sqrt(O - 2.0 * qm - (O - q) * (qm * m)), cs(1.0), sn(0.0);
  pu.c[0] = p;
  for (int i = 1; i < 3; i++) {
    sn.c[1 + i] = P.c[1 + i];
    for (int k = i; k < 3; k++) {
      cs.c[IX[i][k]] = -(P.c[1 + i] * P.c[1 + k]);
      sn.c[IX[i][k]] = P.c[IX[i][k]];
    }
  }
  T M;
  out[3] = out[4] = T(1.0);
  if (sd == 0) {
    M = p;
    A.c[0] = scale(Q.a, p);
    t = pu * (V - R);
    R.c[1] = T(1.0);
  } else {
    T rs(late ? CH.rc : CH.ra), ws = T(late ? CH.vc : CH.va) - rs, o = T(1.0) - p;
    M = T(Q.M);
    out[3] = R.c[0] - rs;
    out[4] = rs - T(2.0 * Q.M);
    U r0(0.0), w0(0.0);
    r0.c[0] = rs;
    w0.c[0] = ws;
    pu.c[0] = o;
    pu.c[1] = T(1.0);
    t = w0 + pu * (V - R - w0);
    R = r0 + pu * (R - r0);
  }
  U rx = nx * cs - ny * sn, ry = nx * sn + ny * cs;
  U me[4] = {t, up_ * (R * rx - A * ry), up_ * (R * ry + A * rx), R * (nz * (O + (O - q) * m))};
  T x[4] = {me[0].c[0], me[1].c[0], me[2].c[0], me[3].c[0]};
  static thread_local T g[4][4], gi[4][4], dg[4][4][4];
  kerrschild(M, A.c[0], R.c[0], x, g, dg);
  T det;
  inverse(g, gi, det);
  T Z[3][4];
  for (int a = 0; a < 3; a++)
    for (int k = 0; k < 4; k++) Z[a][k] = me[k].c[1 + a];
  auto cof = [&](int k) {
    int i[3], o = 0;
    for (int l = 0; l < 4; l++)
      if (l != k) i[o++] = l;
    return Z[0][i[0]] * (Z[1][i[1]] * Z[2][i[2]] - Z[1][i[2]] * Z[2][i[1]]) - Z[0][i[1]] * (Z[1][i[0]] * Z[2][i[2]] - Z[1][i[2]] * Z[2][i[0]]) +
           Z[0][i[2]] * (Z[1][i[0]] * Z[2][i[1]] - Z[1][i[1]] * Z[2][i[0]]);
  };
  T Nt[4], Nr[4] = {T(0.0), Z[1][2] * Z[2][3] - Z[1][3] * Z[2][2], Z[1][3] * Z[2][1] - Z[1][1] * Z[2][3], Z[1][1] * Z[2][2] - Z[1][2] * Z[2][1]};
  for (int k = 0; k < 4; k++) Nt[k] = (k % 2 ? -1.0 : 1.0) * cof(k);
  T tu[4], ru[4], tt(0.0), tr(0.0), rr(0.0);
  for (int a = 0; a < 4; a++) {
    tu[a] = ru[a] = T(0.0);
    for (int b = 0; b < 4; b++) {
      tu[a] = tu[a] + gi[a][b] * Nt[b];
      ru[a] = ru[a] + gi[a][b] * Nr[b];
    }
    tt = tt - tu[a] * Nt[a];
  }
  for (int a = 0; a < 4; a++) {
    tr = tr + tu[a] * Nr[a];
    rr = rr + ru[a] * Nr[a];
  }
  T ds = tr * tr + tt * rr;
  if (!(tt.c[0] > 0 && ds.c[0] > 0)) return false;
  T al = (sqrt(ds) - tr) * inv(tt), l[4], lu[4];
  for (int a = 0; a < 4; a++) {
    l[a] = Nr[a] - al * Nt[a];
    lu[a] = ru[a] - al * tu[a];
  }
  T C[4][4];
  for (int b = 0; b < 4; b++)
    for (int c = b; c < 4; c++) {
      T s(0.0);
      for (int a = 0; a < 4; a++) s = s + lu[a] * (0.5 * (dg[b][a][c] + dg[c][a][b] - dg[a][b][c]));
      C[b][c] = C[c][b] = s;
    }
  T s[2][2], h[2][2];
  for (int a = 0; a < 2; a++)
    for (int b = a; b < 2; b++) {
      T z(0.0), y(0.0);
      for (int k = 0; k < 4; k++) {
        y = y - l[k] * me[k].c[IX[1 + a][1 + b]];
        for (int j = 0; j < 4; j++) {
          T v = Z[1 + a][k] * Z[1 + b][j];
          z = z + g[k][j] * v;
          y = y - C[k][j] * v;
        }
      }
      s[a][b] = s[b][a] = z;
      h[a][b] = h[b][a] = y;
    }
  out[0] = (s[1][1] * h[0][0] - 2.0 * (s[0][1] * h[0][1]) + s[0][0] * h[1][1]) * inv(s[0][0] * s[1][1] - s[0][1] * s[0][1]);
  out[1] = tt;
  out[2] = Nt[0];
  return true;
}
// functions on the surface sd (notation of CONDITIONS.md, Section 1, D_s f = Z d_tau f - 2c(1-c) d_tau mu d_c f): [0] Z,[1] Y,[2] R,[3] V,[4] D V,[5] D w,[6] D what,[7] M8 (o) or M9 (i): right minus left side,[8] -D R,[9] what,[10] (i) V-v*(R)
static const int NB = 11;
static void boundary(const TimeData &D, int sd, const T &X, T *out) {
  Pos p = position(T(sd ? 0.0 : 1.0), X);
  T e[4][10];
  embjets(D, sd, p.c, e);
  const T &c = p.c;
  T s2 = T(1.0) - c, m = e[2][0], Z = T(1.0) + s2 * m - 2.0 * (c * m) + 2.0 * (c * (s2 * e[2][2])), Y = T(1.0) - 2.0 * (c * m) - (c * s2) * (m * m),
    k = 2.0 * (c * (s2 * e[2][1]));
  auto Df = [&](int f) { return e[f][1] * Z - k * e[f][2]; };
  T R = e[0][0], dR = Df(0), dV = Df(1), fr, wh;
  if (sd == 0) {
    T i = inv(R);
    wh = e[1][0] - R + i;
    fr = T(1.0) + i * i;
  } else {
    T M(S.sd[1].M), i = inv(R - M);
    wh = e[1][0] - R + 0.5 * (M * (M * i));
    fr = T(1.0) + 0.5 * ((M * i) * (M * i));
  } // d what = dV - fr dR
  T wc = e[1][2] - fr * e[0][2], lhs = 4.0 * ((c * s2) * (Y * (wc * wc)));
  out[0] = Z;
  out[1] = Y;
  out[2] = R;
  out[3] = e[1][0];
  out[4] = dV;
  out[5] = dV - dR;
  out[6] = dV - fr * dR;
  out[7] = (sd == 0 ? (T(8.0) - s2 * Y) * (Z * Z) : T(I(S.sd[1].M) * I(S.sd[1].M)) * (Z * Z)) - lhs;
  out[8] = -dR;
  out[9] = wh;
  out[10] = sd ? e[1][0] - vstar(R) : T(1.0);
}
// ---- box tests
static bool cholinv(int n, const double *A, double *P) {
  std::vector<double> L(n * n, 0.0);
  for (int j = 0; j < n; j++) {
    double s = A[j * n + j];
    for (int k = 0; k < j; k++) s -= L[j * n + k] * L[j * n + k];
    if (!(s > 0)) return false;
    L[j * n + j] = std::sqrt(s);
    for (int i = j + 1; i < n; i++) {
      double r = A[i * n + j];
      for (int k = 0; k < j; k++) r -= L[i * n + k] * L[j * n + k];
      L[i * n + j] = r / L[j * n + j];
    }
  }
  for (int i = 0; i < n * n; i++) P[i] = 0;
  for (int i = 0; i < n; i++) {
    P[i * n + i] = 1 / L[i * n + i];
    for (int j = 0; j < i; j++) {
      double s = 0;
      for (int k = j; k < i; k++) s += L[i * n + k] * P[k * n + j];
      P[i * n + j] = -s / L[i * n + i];
    }
  }
  return true;
}
// M(d)>0 on the box if ||P M(d) P^T - 1||_infinity < 1 with P any invertible matrix (lower triangular with positive diagonal); returns 1-bound ; w: share of the directions
static double lmi(int n, const T *m, double *w) {
  double A[25], P[25];
  static thread_local int id[25];
  {
    int o = 0;
    for (int i = 0; i < n; i++)
      for (int j = i; j < n; j++, o++) id[i * n + j] = id[j * n + i] = o;
  }
  for (int i = 0; i < n * n; i++) A[i] = m[id[i]].c[0];
  for (int i = 0; i < 3; i++) w[i] = 0;
  if (!cholinv(n, A, P)) return -1;
  double B[25];
  for (int i = 0; i < n * n; i++) B[i] = 0;
  double top[3] = {0, 0, 0};
  for (int k = 0; k < NC; k++) {
    bool z = true;
    for (int o = 0; o < n * (n + 1) / 2; o++)
      if (m[o].c[k] != 0) z = false;
    if (z) continue;
    double Q[25];
    for (int i = 0; i < n; i++)
      for (int j = 0; j < n; j++) {
        double s = 0;
        for (int l = 0; l <= i; l++) s += P[i * n + l] * m[id[l * n + j]].c[k];
        Q[i * n + j] = s;
      }
    double mx = 0;
    for (int i = 0; i < n; i++) {
      double rs = 0;
      for (int j = 0; j < n; j++) {
        double s = 0;
        for (int l = 0; l <= j; l++) s += Q[i * n + l] * P[j * n + l];
        if (k == 0 && i == j) s -= 1;
        B[i * n + j] += std::fabs(s);
        rs += std::fabs(s);
      }
      mx = std::max(mx, rs);
    }
    if (k)
      for (int q = 0; q < 3; q++) {
        double u = mx * IN.e[k][q] / IN.dg[k];
        w[q] += u;
        if (IN.dg[k] == K) top[q] += u;
      }
  }
  // remainder radii and rounding of the products above: |P| (R + c*UR*N) |P|^T , N = entrywise norm
  double rt = 0;
  for (int i = 0; i < n; i++)
    for (int j = 0; j < n; j++) {
      double s = 0;
      for (int l = 0; l <= i; l++)
        for (int q = 0; q <= j; q++) {
          const T &t = m[id[l * n + q]];
          s += std::fabs(P[i * n + l]) * (t.r + 40 * UR * t.norm()) * std::fabs(P[j * n + q]);
        }
      s = s * GR + (i == j ? 4 * UR : 0);
      B[i * n + j] += s;
      rt = std::max(rt, s * n);
    }
  double b = 0;
  for (int i = 0; i < n; i++) {
    double s = 0;
    for (int j = 0; j < n; j++) s += B[i * n + j];
    if (!(s < 1e300)) return NaN;
    if (s > b) b = s;
  }
  double ts = top[0] + top[1] + top[2] + 1e-300;
  for (int q = 0; q < 3; q++) w[q] += rt * top[q] / ts;
  return 1 - b * (1 + 1e-10);
}
static double scalar(const T &t, double *w) {
  double c = t.c[0];
  if (!(c > 0)) return -1;
  double ts = 1e-300, tp[3] = {0, 0, 0};
  for (int q = 0; q < 3; q++) w[q] = 0;
  for (int k = 1; k < NC; k++)
    for (int q = 0; q < 3; q++) {
      double u = std::fabs(t.c[k]) * IN.e[k][q] / IN.dg[k];
      w[q] += u;
      if (IN.dg[k] == K) {
        tp[q] += u;
        ts += u;
      }
    }
  for (int q = 0; q < 3; q++) w[q] = (w[q] + t.r * tp[q] / ts) / c;
  double l = low(t);
  return l < 1e300 ? l / c : NaN;
}
static void take(double s, const double *ws, double &sl, double *w, int k, int *wh) {
  if (s < sl) {
    sl = s;
    for (int i = 0; i < 3; i++) w[i] = ws[i];
    *wh = k;
  }
}
// slack>0: everything proved on the box ; -1: a centre value has the wrong sign ; NaN: no enclosure ; otherwise w = share of the three directions, wh = the condition that decides
static double test_int(const TimeData &D, double uc, double hu, double Xc, double hX, double *w, int *wh) {
  static thread_local T o[NI];
  *wh = -1;
  if (!interior(D, position(var(uc, hu, 1), var(Xc, hX, 2)), o, nullptr)) return -1;
  double ws[3], sl = lmi(5, o, w);
  *wh = 0;
  if (sl == -1) return -1;
  if (std::isnan(sl)) return NaN;
  double s = lmi(3, o + 20, ws);
  if (s == -1) {
    *wh = 20;
    return -1;
  }
  if (std::isnan(s)) return NaN;
  take(s, ws, sl, w, 20, wh);
  for (int k = 15; k < 20; k++) {
    s = scalar(o[k], ws);
    if (std::isnan(s)) return NaN;
    if (s == -1) {
      *wh = k;
      return -1;
    }
    take(s, ws, sl, w, k, wh);
  }
  return sl;
}
static double speed = 0;
// volume kinds (tau,p,X): 0 main conditions M1,M4,M5 (p=u) ; 1 M12(s) (p=u) ; 2 M12(o) (p=e) ; 3,4 M12(i) with (r_a,v_a),(r_c,v_c) (p=e) ; 5 s>speed for M13 (p=u)
static double test(int kind, const TimeData &D, double pc, double hp, double Xc, double hX, double *w, int *wh) {
  if (kind == 0) return test_int(D, pc, hp, Xc, hX, w, wh);
  T o[5];
  T P = var(pc, hp, 1), X = var(Xc, hX, 2);
  int n = 0;
  *wh = -1;
  if (kind == 1) {
    if (!spheres(D, position(P, X), o)) return -1;
    o[1] = o[2];
    n = 2;
  } else if (kind >= 2 && kind <= 4) {
    if (!cuts(D, kind > 2, P, X, o, kind == 4)) return -1;
    n = 5;
  } else if (kind == 5) {
    if (!spheres(D, position(P, X), o)) return -1;
    o[0] = o[1] - T(speed);
    n = 1;
  } else return NaN;
  double sl = 1e9, ws[3];
  for (int k = 0; k < n; k++) {
    double s = scalar(o[k], ws);
    if (std::isnan(s)) return NaN;
    if (s == -1) {
      *wh = k;
      return -1;
    }
    take(s, ws, sl, w, k, wh);
  }
  return sl;
}
// surface kinds (tau,X): 0 layer M2, M3 ; 1 M6 to M9 (first part), M11 ; 2 M10 on Sigma_o ; 3 M14 at tau=0 ; 4 M14, M15 at tau_b ; 5 R>2m ; 6 R<2m (sd=1), R<1 (sd=0) ; 7 -D R>0
static int conds(const TimeData &D, int kind, int sd, const T &X, T *o) {
  T b[NB];
  boundary(D, sd, X, b);
  int n = 0;
  T R = b[2], V = b[3], m2(2.0 * S.sd[1].M);
  if (kind == 1) {
    o[n++] = b[0];
    o[n++] = b[1];
    o[n++] = sd ? R - T(CH.m) : R - T(0.75);
    o[n++] = b[4];
    o[n++] = b[5];
    o[n++] = b[6];
    o[n++] = b[7];
    if (sd) o[n++] = b[10];
  } else if (kind == 2) {
    o[n++] = low(T(1.0) - R) > 0 ? T(1.0) : b[8];
  } else if (kind == 3) {
    T va(CH.va), ra(CH.ra), r0(S.sd[1].R0);
    o[n++] = ra - m2;
    o[n++] = r0 - ra;
    o[n++] = V - va;
    o[n++] = Uf(va, ra) - Uf(V, R);
  } else if (kind == 4) {
    T va(CH.va), ra(CH.ra), vc(CH.vc), rc(CH.rc), v1(CH.v1);
    o[n++] = R - m2;
    o[n++] = Uf(V, R) - Uf(va, ra);
    o[n++] = v1 - T(CH.vs);
    o[n++] = vc - v1;
    o[n++] = rc - m2;
    o[n++] = V - vc;
    o[n++] = R - rc;
    o[n++] = Uf(vc, rc) - Uf(V, R);
    o[n++] = 2.0 * ((rc - m2) * inv(T(1.0) - m2 * inv(rc))) - (vc - v1);
  } else if (kind == 5) o[n++] = R - m2;
  else if (kind == 6) o[n++] = (sd ? m2 : T(1.0)) - R;
  else if (kind == 7) o[n++] = b[8];
  return n;
}
static double test_surf(const TimeData &D, int kind, int sd, double X, double h, double *w, int *wh) {
  static thread_local T o[NS];
  double ws[3];
  *wh = 0;
  if (kind > 0) {
    int n = conds(D, kind, sd, var(X, h, 1), o);
    double sl = 1e9;
    if (!n) return NaN;
    for (int k = 0; k < n; k++) {
      double s = scalar(o[k], ws);
      if (std::isnan(s)) return NaN;
      if (s == -1) {
        *wh = k;
        return -1;
      }
      take(s, ws, sl, w, k, wh);
    }
    return sl;
  }
  surface(D, sd, var(X, h, 1), o);
  double sl = lmi(4, o, w);
  if (sl == -1) return -1;
  if (std::isnan(sl)) return NaN;
  for (int k = 10; k < 20; k++) {
    double s = scalar(o[k], ws);
    if (std::isnan(s)) return NaN;
    if (s == -1) {
      *wh = k;
      return -1;
    }
    take(s, ws, sl, w, k, wh);
  }
  for (int k = 20; k < 26; k++) {
    if (std::isnan(o[k].norm() + o[k].r)) return NaN;
    if (low(o[k]) > 0 || low(-o[k]) > 0) {
      *wh = k;
      return -1;
    }
  }
  return sl;
} // h- = h+ is an identity; a box where it is refuted is an error
// Boxes: all centres and half widths are dyadic doubles; bisection is exact and is checked, so the closed boxes cover the closed set [t0,t1]x[p0,p1]x[x0,x1].
struct Slab {
  double c, h;
  int lev;
};
struct Cell {
  double u, x, hu, hx;
  int d;
};
static bool halves(double c, double h, double &c1, double &c2, double &h2) {
  h2 = 0.5 * h;
  c1 = c - h2;
  c2 = c + h2;
  volatile double a = c - h, b = c + h, a1 = c1 - h2, b1 = c1 + h2, a2 = c2 - h2, b2 = c2 + h2;
  volatile double u = c - a, v = b - c;
  return a == a1 && b1 == c && a2 == c && b2 == b && u == h && v == h;
}
static bool split(double a, double b, int n, std::vector<double> &c, double &h) {
  if (!(b > a) || n < 1 || (n & (n - 1))) return false;
  h = 0.5 * (b - a) / n;
  double e = a;
  for (int i = 0; i < n; i++) {
    volatile double m = e + h, f = m + h, x = m - h, y = f - h;
    if (x != e || y != m || !(f > m && m > e)) return false;
    c.push_back(double(m));
    e = f;
  }
  return e == b;
} // n closed intervals that meet exactly
// res: 0 evaluations, 1 proved boxes, 2 smallest slack, 3 volume proved, 4.. failing box (tau,p,X,half widths), 10 condition ; for code 0: 4..6 smallest half widths
extern "C" int certify_volume(int kind, double t0, double t1, double p0, double p1, double x0, double x1, double spd, int np, int nx, int maxdepth,
                              double *res) {
  long ev = 0, pr = 0;
  double ms = 1e9, vol = 0, mt = 1, mu = 1, mX = 1;
  speed = spd;
  struct Work {
    Slab s;
    std::vector<Cell> cs;
  };
  std::vector<Work> wk;
  std::vector<double> ct, cp, cX;
  double ht, hp, hX;
  if (!split(t0, t1, 1, ct, ht) || !split(p0, p1, np, cp, hp) || !split(x0, x1, nx, cX, hX)) return 9;
  std::vector<Cell> init;
  for (double a : cp)
    for (double b : cX) init.push_back({a, b, hp, hX, 0});
  wk.push_back({{ct[0], ht, 0}, init});
  auto fail = [&](int code, const Slab &s, const Cell &k, int wh) {
    res[0] = ev;
    res[1] = pr;
    res[2] = ms;
    res[3] = vol;
    res[4] = s.c;
    res[5] = k.u;
    res[6] = k.x;
    res[7] = s.h;
    res[8] = k.hu;
    res[9] = k.hx;
    res[10] = wh;
    return code;
  };
  while (!wk.empty()) {
    Work W = wk.back();
    wk.pop_back();
    TimeData D = timedata(W.s.c, W.s.h);
    std::vector<Cell> todo = W.cs, later;
    while (!todo.empty()) {
      Cell k = todo.back();
      todo.pop_back();
      double w[3] = {0, 0, 0};
      int wh = 0;
      double s = test(kind, D, k.u, k.hu, k.x, k.hx, w, &wh);
      ev++;
      if (s > 0) {
        pr++;
        vol += 8 * W.s.h * k.hu * k.hx;
        ms = std::min(ms, s);
        mt = std::min(mt, W.s.h);
        mu = std::min(mu, k.hu);
        mX = std::min(mX, k.hx);
        continue;
      }
      bool bad = std::isnan(s) || std::isnan(w[0] + w[1] + w[2]);
      bool cen = s == -1;
      double hm = std::max(k.hu, k.hx);
      int dir;
      if (cen) {
        double q[3];
        int wq;
        if (test(kind, timedata(W.s.c, 0), k.u, 0, k.x, 0, q, &wq) == -1) return fail(1, W.s, k, wq);
        dir = W.s.h > hm ? 0 : (k.hu >= k.hx ? 1 : 2);
      } else if (bad) dir = W.s.h > hm ? 0 : (k.hu >= k.hx ? 1 : 2);
      else dir = w[0] >= w[1] && w[0] >= w[2] ? 0 : (w[1] >= w[2] ? 1 : 2);
      if (dir == 0) {
        later.push_back(k);
        continue;
      }
      if (k.d >= maxdepth) return fail(2, W.s, k, wh);
      Cell a = k, b = k;
      a.d = b.d = k.d + 1;
      double h2;
      if (dir == 1) {
        if (!halves(k.u, k.hu, a.u, b.u, h2)) return fail(8, W.s, k, wh);
        a.hu = b.hu = h2;
      } else {
        if (!halves(k.x, k.hx, a.x, b.x, h2)) return fail(8, W.s, k, wh);
        a.hx = b.hx = h2;
      }
      todo.push_back(a);
      todo.push_back(b);
    }
    if (!later.empty()) {
      if (W.s.lev >= maxdepth) return fail(3, W.s, later[0], -1);
      Slab a = W.s, b = W.s;
      a.lev = b.lev = W.s.lev + 1;
      double h2;
      if (!halves(W.s.c, W.s.h, a.c, b.c, h2)) return fail(8, W.s, later[0], -1);
      a.h = b.h = h2;
      wk.push_back({b, later});
      wk.push_back({a, later});
    }
  }
  res[0] = ev;
  res[1] = pr;
  res[2] = ms;
  res[3] = vol;
  res[4] = mt;
  res[5] = mu;
  res[6] = mX;
  return vol == (t1 - t0) * (p1 - p0) * (x1 - x0) ? 0 : 7;
}
extern "C" int certify_surface(int kind, int sd, double t0, double t1, int nx, int maxdepth, double *res) {
  struct C {
    double t, x, ht, hx;
    int d;
  };
  std::vector<C> td;
  std::vector<double> ct, cX;
  double h0, hX;
  if (!split(t0, t1, 1, ct, h0) || !split(0, 1, nx, cX, hX)) return 9;
  for (double x : cX) td.push_back({ct[0], x, h0, hX, 0});
  long ev = 0, pr = 0;
  double ms = 1e9, vol = 0, mt = 1, mX = 1;
  while (!td.empty()) {
    C k = td.back();
    td.pop_back();
    TimeData D = timedata(k.t, k.ht);
    double W[3] = {0, 0, 0};
    int wh = 0;
    double s = test_surf(D, kind, sd, k.x, k.hx, W, &wh);
    ev++;
    if (s > 0) {
      pr++;
      vol += 4 * k.ht * k.hx;
      ms = std::min(ms, s);
      mt = std::min(mt, k.ht);
      mX = std::min(mX, k.hx);
      continue;
    }
    bool bad = std::isnan(s) || std::isnan(W[0] + W[1]) || s == -1;
    auto fail = [&](int code) {
      res[0] = ev;
      res[1] = pr;
      res[2] = ms;
      res[3] = vol;
      res[4] = k.t;
      res[5] = 0;
      res[6] = k.x;
      res[7] = k.ht;
      res[8] = 0;
      res[9] = k.hx;
      res[10] = wh;
      return code;
    };
    if (s == -1) {
      double q[3];
      int wq;
      if (test_surf(timedata(k.t, 0), kind, sd, k.x, 0, q, &wq) == -1) {
        wh = wq;
        return fail(1);
      }
    }
    if (k.d >= maxdepth) return fail(2);
    int dir = bad ? (k.ht > k.hx ? 0 : 1) : (W[0] > W[1] ? 0 : 1);
    C a = k, b = k;
    a.d = b.d = k.d + 1;
    double h2;
    if (dir == 0) {
      if (!halves(k.t, k.ht, a.t, b.t, h2)) return fail(8);
      a.ht = b.ht = h2;
    } else {
      if (!halves(k.x, k.hx, a.x, b.x, h2)) return fail(8);
      a.hx = b.hx = h2;
    }
    td.push_back(a);
    td.push_back(b);
  }
  res[0] = ev;
  res[1] = pr;
  res[2] = ms;
  res[3] = vol;
  res[4] = mt;
  res[6] = mX;
  return vol == t1 - t0 ? 0 : 7;
}
// rigorous enclosures of R, V, V-R, what on the surface sd for tau in [t0,t1], X in [x0,x1] : out = lo,hi,lo,hi,lo,hi,lo,hi
extern "C" int ranges(int sd, double t0, double t1, double x0, double x1, int nt, int nx, double *out) {
  std::vector<double> ct, cX;
  double ht, hX;
  if (!split(t0, t1, nt, ct, ht) || !split(x0, x1, nx, cX, hX)) return 9;
  for (int k = 0; k < 4; k++) {
    out[2 * k] = INFINITY;
    out[2 * k + 1] = -INFINITY;
  }
  T b[NB];
  for (double t : ct) {
    TimeData D = timedata(t, ht);
    for (double x : cX) {
      boundary(D, sd, var(x, hX, 1), b);
      T o[4] = {b[2], b[3], b[3] - b[2], b[9]};
      for (int k = 0; k < 4; k++) {
        double l = low(o[k]), h = -low(-o[k]);
        if (!(l <= h)) return 1;
        out[2 * k] = std::min(out[2 * k], l);
        out[2 * k + 1] = std::max(out[2 * k + 1], h);
      }
    }
  }
  return 0;
}
extern "C" void choice(double *z) {
  I q[6] = {CH.vs, CH.ra, CH.rc, CH.vc, CH.v1, CH.va};
  for (int i = 0; i < 6; i++) {
    z[2 * i] = q[i].l;
    z[2 * i + 1] = q[i].h;
  }
}
extern "C" int ncoef() { return NC + 1; }
extern "C" int nint() { return NI; }
extern "C" int nsurf() { return NS; }
extern "C" int degree() { return K; }
static void put(const T *o, int n, double *out) {
  for (int k = 0; k < n; k++) {
    for (int i = 0; i < NC; i++) out[k * (NC + 1) + i] = o[k].c[i];
    out[k * (NC + 1) + NC] = o[k].r;
  }
}
extern "C" int eval_interior(double t, double u, double X, double ht, double hu, double hX, double *out, double *fr) {
  TimeData D = timedata(t, ht);
  static T o[NI];
  if (!interior(D, position(var(u, hu, 1), var(X, hX, 2)), o, (double (*)[4])fr)) return 1;
  put(o, NI, out);
  return 0;
}
extern "C" void eval_surface(int sd, double t, double X, double ht, double hX, double *out) {
  TimeData D = timedata(t, ht);
  static T o[NS];
  surface(D, sd, var(X, hX, 1), o);
  put(o, NS, out);
}
extern "C" int eval_extra(int kind, double t, double p, double X, double ht, double hp, double hX, double *out) {
  TimeData D = timedata(t, ht);
  T o[5], P = var(p, hp, 1), Xm = var(X, hX, 2);
  bool ok = kind == 1 || kind == 5 ? spheres(D, position(P, Xm), o) : cuts(D, kind > 2, P, Xm, o, kind == 4);
  if (kind == 1 || kind == 5) o[3] = o[4] = T(1.0);
  put(o, 5, out);
  return !ok;
}
// for the tests: elementary functions of the model c0+c1 x0+c2 x1 : op 0 inv, 1 sqrt, 2 log, 3 square, 4 the square of (c0+c1 x0+c2 x1)(c0-c1 x0+c2 x2)
extern "C" void eval_elem(int op, double c0, double c1, double c2, double *out) {
  T a(c0);
  a.c[1] = c1;
  a.c[2] = c2;
  T b(c0);
  b.c[1] = -c1;
  b.c[3] = c2;
  T o = op == 0 ? inv(a) : op == 1 ? sqrt(a) : op == 2 ? log(a) : op == 3 ? a * a : a * b * (a * b);
  put(&o, 1, out);
}
extern "C" int eval_boundary(int kind, int sd, double t, double X, double ht, double hX, double *out) {
  TimeData D = timedata(t, ht);
  T o[NB];
  int n = NB;
  if (kind) n = conds(D, kind, sd, var(X, hX, 1), o);
  else boundary(D, sd, var(X, hX, 1), o);
  put(o, n, out);
  return n;
}
extern "C" double slack_volume(int kind, double spd, double t, double p, double X, double ht, double hp, double hX, double *w, int *wh) {
  speed = spd;
  TimeData D = timedata(t, ht);
  return test(kind, D, p, hp, X, hX, w, wh);
}
extern "C" double slack_surface(int kind, int sd, double t, double X, double ht, double hX, double *w, int *wh) {
  TimeData D = timedata(t, ht);
  return test_surf(D, kind, sd, X, hX, w, wh);
}
