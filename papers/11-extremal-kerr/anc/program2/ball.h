// Ball arithmetic, bivariate Taylor algebra, Taylor models.
// ASSUMPTION: IEEE 754 binary64, rounding to nearest, no flush to zero, no fast-math, no contraction (-ffp-contract=off).
// A ball (m,r), r>=0, is the interval [m-r,m+r] of real numbers.  For z=fl(x op y): |z-(x op y)| <= u|z| + 2^-1074, u=2^-53.
// Every radius is a sum of at most 60 rounded non-negative terms, so its relative error is below 64u; it is multiplied by
// G=1+2^-46=1+128u and increased by TINY=1e-290 (underflow).  Rounding errors of midpoints are added to the radius (constants below).
#pragma once
#include <cstdint>
#include <cstring>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <algorithm>
#include <vector>
#include <string>
#include <utility>
#define REQUIRE(c)                                                                                                                                             \
  do {                                                                                                                                                         \
    if (!(c)) {                                                                                                                                                \
      std::fprintf(stderr, "assertion failed: %s, %s:%d\n", #c, __FILE__, __LINE__);                                                                           \
      std::abort();                                                                                                                                            \
    }                                                                                                                                                          \
  } while (0)
static const double E8 = 0x1p-50, E32 = 0x1p-48, G = 1 + 0x1p-46, TINY = 1e-290;
static thread_local bool bad = false; // set when a function is evaluated outside its domain; the box is then not accepted
static inline double ab(double x) { return std::fabs(x); }
struct B {
  double m, r;
  B() : m(0), r(0) {}
  B(double x) : m(x), r(0) {}
  B(double m_, double r_) : m(m_), r(r_) { REQUIRE(r_ >= 0); }
  double lo() const { return (m - r) - E8 * (ab(m) + r) - TINY; }
  double hi() const { return (m + r) + E8 * (ab(m) + r) + TINY; }
  double mag() const { return (ab(m) + r) * G + TINY; }
};
static inline B hull(double lo, double hi) {
  REQUIRE(lo <= hi);
  double m = lo + 0.5 * (hi - lo);
  double r = std::max(hi - m, m - lo);
  return B(m, r * G + E8 * ab(m) + TINY);
}
static inline B operator+(const B &a, const B &b) {
  B o;
  o.m = a.m + b.m;
  o.r = (a.r + b.r + E8 * ab(o.m)) * G + TINY;
  return o;
}
static inline B operator-(const B &a, const B &b) {
  B o;
  o.m = a.m - b.m;
  o.r = (a.r + b.r + E8 * ab(o.m)) * G + TINY;
  return o;
}
static inline B operator-(const B &a) {
  B o;
  o.m = -a.m;
  o.r = a.r;
  return o;
}
static inline B operator*(const B &a, const B &b) {
  B o;
  o.m = a.m * b.m;
  o.r = ((ab(a.m) + a.r) * b.r + a.r * ab(b.m) + E8 * ab(o.m)) * G + TINY;
  return o;
}
static inline B fail_() {
  bad = true;
  B o;
  o.m = 0;
  o.r = INFINITY;
  return o;
}
static inline B inv(const B &a) {
  double M = ab(a.m), l = M - a.r;
  if (!(l > 1e-140) || !(M < 1e140)) return fail_();
  B o;
  o.m = 1 / a.m;
  o.r = (a.r / (M * l) * G + E8 * ab(o.m)) * G + TINY;
  return o;
}
static inline B sqrt(const B &a) {
  double l = (a.m - a.r) * (1 - 0x1p-50);
  if (!(l > 1e-280)) return fail_();
  B o;
  o.m = std::sqrt(a.m);
  o.r = (a.r / (o.m + std::sqrt(l)) * G + E8 * o.m) * G + TINY;
  return o;
}
static inline bool pos(const B &a) { return a.m - a.r > E8 * (ab(a.m) + a.r) + TINY; } // certainly > 0 (false for NaN)
static inline bool meet(const B &a, const B &b) { return a.lo() <= b.hi() && b.lo() <= a.hi(); }

// Taylor coefficients in two variables (t,q), total order <= K : coefficient of dt^i dq^j, each a ball
static constexpr int t2id(int i, int j) { return (i + j) * (i + j + 1) / 2 + j; }
template <int K> struct T2 {
  static constexpr int N = (K + 1) * (K + 2) / 2;
  double m[N], r[N];
  T2() {}
  T2(double x) {
    for (int k = 0; k < N; k++) m[k] = r[k] = 0;
    m[0] = x;
  }
  B at(int k) const {
    B o;
    o.m = m[k];
    o.r = r[k];
    return o;
  }
  void set(int k, const B &b) {
    m[k] = b.m;
    r[k] = b.r;
  }
};
#define TK template <int K> static inline
TK T2<K> operator+(const T2<K> &a, const T2<K> &b) {
  T2<K> o;
  for (int k = 0; k < o.N; k++) o.set(k, a.at(k) + b.at(k));
  return o;
}
TK T2<K> operator-(const T2<K> &a, const T2<K> &b) {
  T2<K> o;
  for (int k = 0; k < o.N; k++) o.set(k, a.at(k) - b.at(k));
  return o;
}
TK T2<K> operator*(const T2<K> &a, const T2<K> &b) {
  T2<K> o;
  double s[o.N], t[o.N];
  for (int k = 0; k < o.N; k++) s[k] = t[k] = 0; // at most 49 products per coefficient (K<=12): midpoint error <= 50u sum|terms| < 2 E32 sum
  for (int n = 0; n <= K; n++)
    for (int j = 0; j <= n; j++) {
      int x = t2id(n - j, j);
      double am = a.m[x], ar = a.r[x], A = ab(am) + ar;
      if (A == 0) continue;
      for (int p = 0; p + n <= K; p++) {
        int y = t2id(p, 0), z = t2id(n - j + p, j);
        const double *bm = b.m + y, *br = b.r + y;
        double *S = s + z, *Tt = t + z;
        for (int l = 0; l <= p; l++) {
          double q = am * bm[l];
          S[l] += q;
          Tt[l] += A * br[l] + ar * ab(bm[l]) + 2 * E32 * ab(q);
        }
      }
    }
  for (int k = 0; k < o.N; k++) {
    o.m[k] = s[k];
    o.r[k] = t[k] * (1 + 0x1p-44) + TINY;
  }
  return o;
} // up to 49*3 terms: relative error of the sum below 2^-45
TK T2<K> operator*(const B &c, const T2<K> &a) {
  T2<K> o;
  for (int k = 0; k < o.N; k++) o.set(k, c * a.at(k));
  return o;
}
TK T2<K> operator*(double c, const T2<K> &a) { return B(c) * a; }
TK T2<K> operator+(double c, const T2<K> &a) {
  T2<K> o = a;
  o.set(0, B(c) + a.at(0));
  return o;
}
TK T2<K> operator+(const B &c, const T2<K> &a) {
  T2<K> o = a;
  o.set(0, c + a.at(0));
  return o;
}
TK T2<K> operator-(double c, const T2<K> &a) { return c + (-1.0) * a; }
TK T2<K> operator-(const T2<K> &a, double c) { return (-c) + a; }
TK T2<K> inv(const T2<K> &a) {
  T2<K> o(0.0);
  B i0 = inv(a.at(0));
  o.set(0, i0);
  for (int n = 1; n <= K; n++)
    for (int j = 0; j <= n; j++) {
      int i = n - j;
      B s(0.0);
      for (int k = 0; k <= i; k++)
        for (int l = 0; l <= j; l++)
          if (k + l > 0) s = s + a.at(t2id(k, l)) * o.at(t2id(i - k, j - l));
      o.set(t2id(i, j), -(i0 * s));
    }
  return o;
}

// Taylor models: f(u) = sum_{|k|<=P} c_k u^k + e(u), |e|<=r, for all u in [-1,1]^V
constexpr int cbin(int n, int k) {
  int r = 1;
  for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
  return r;
}
template <int V, int P> struct TMidx {
  int n;
  int e[cbin(V + P, V)][3];
  int deg[cbin(V + P, V)];
  int np;
  int a[cbin(2 * V + P, P)], b[cbin(2 * V + P, P)], c[cbin(2 * V + P, P)];
  constexpr int find(int x, int y, int z) const {
    for (int i = 0; i < n; i++)
      if (e[i][0] == x && e[i][1] == y && e[i][2] == z) return i;
    return -1;
  }
  constexpr TMidx() : n(0), e(), deg(), np(0), a(), b(), c() {
    for (int d = 0; d <= P; d++)
      for (int i = d; i >= 0; i--)
        for (int j = d - i; j >= 0; j--) {
          int k = d - i - j;
          if (V == 2 && k) continue;
          e[n][0] = i;
          e[n][1] = j;
          e[n][2] = k;
          deg[n] = d;
          n++;
        }
    for (int i = 1; i < n; i++)
      for (int j = 1; j < n; j++)
        if (deg[i] + deg[j] <= P) {
          a[np] = i;
          b[np] = j;
          c[np] = find(e[i][0] + e[j][0], e[i][1] + e[j][1], e[i][2] + e[j][2]);
          np++;
        }
  }
};
template <int V_, int P_> struct TM {
  static constexpr int V = V_, P = P_, N = cbin(V_ + P_, V_);
  static constexpr TMidx<V_, P_> I{};
  double c[N], r;
  bool nz;
  TM() {}
  TM(double x) {
    for (int k = 1; k < N; k++) c[k] = 0;
    c[0] = x;
    r = 0;
    nz = x != 0;
  }
  TM(const B &x) : TM(x.m) {
    r = x.r;
    nz = nz || r > 0;
  }
  static TM var(double m, double h, int i) {
    TM o(m);
    o.c[1 + i] = h;
    o.nz = true;
    return o;
  } // m + h u_i, exact
  void norms(double q[P + 1]) const {
    for (int d = 0; d <= P; d++) q[d] = 0;
    for (int k = 0; k < N; k++) q[I.deg[k]] += ab(c[k]);
  }
  double mag() const {
    double s = 0;
    for (int k = 0; k < N; k++) s += ab(c[k]);
    return (s + r) * G;
  }
  double dev() const {
    double s = 0;
    for (int k = 1; k < N; k++) s += ab(c[k]);
    return (s + r) * G;
  } // |f-c_0| <= dev
  B range() const {
    B o;
    o.m = c[0];
    o.r = dev();
    return o;
  }
};
#define TV template <int V, int P> static inline
TV TM<V, P> lc(const TM<V, P> &a, const TM<V, P> &b, double s) {
  if (!b.nz) return a;
  TM<V, P> o;
  double n = 0;
  for (int k = 0; k < o.N; k++) {
    o.c[k] = a.c[k] + s * b.c[k];
    n += ab(o.c[k]);
  }
  o.r = (a.r + b.r + E8 * n) * G + TINY;
  o.nz = true;
  return o;
} // s=+-1
TV TM<V, P> operator+(const TM<V, P> &a, const TM<V, P> &b) { return lc(a, b, 1.0); }
TV TM<V, P> operator-(const TM<V, P> &a, const TM<V, P> &b) { return lc(a, b, -1.0); }
TV TM<V, P> operator-(const TM<V, P> &a) {
  TM<V, P> o = a;
  for (int k = 0; k < o.N; k++) o.c[k] = -o.c[k];
  return o;
}
TV TM<V, P> &operator+=(TM<V, P> &a, const TM<V, P> &b) {
  a = lc(a, b, 1.0);
  return a;
}
TV TM<V, P> &operator-=(TM<V, P> &a, const TM<V, P> &b) {
  a = lc(a, b, -1.0);
  return a;
}
template <class T, size_t... i>
static inline void pairs(double *__restrict o, const double *__restrict a, const double *__restrict b, std::index_sequence<i...>) {
  ((o[T::I.c[i]] += a[T::I.a[i]] * b[T::I.b[i]]), ...);
}
TV TM<V, P> operator*(const TM<V, P> &a, const TM<V, P> &b) {
  typedef TM<V, P> T;
  if (!a.nz || !b.nz) return T(0.0);
  T o;
  double x = a.c[0], y = b.c[0];
  for (int k = 1; k < T::N; k++) o.c[k] = x * b.c[k] + y * a.c[k];
  o.c[0] = x * y;
  pairs<T>(o.c, a.c, b.c, std::make_index_sequence<T::I.np>());
  double p[P + 1], q[P + 1];
  a.norms(p);
  b.norms(q);
  double A = 0, Bb = 0, h = 0;
  for (int d = 0; d <= P; d++) {
    A += p[d];
    Bb += q[d];
  }
  double tail = 0;
  for (int d = 1; d <= P; d++) {
    tail += q[P + 1 - d];
    h += p[d] * tail;
  }
  o.r = (h + A * b.r + Bb * a.r + a.r * b.r + E32 * (A * Bb)) * G + TINY;
  o.nz = true;
  return o;
} // at most 20 products per coefficient
TV TM<V, P> operator*(double s, const TM<V, P> &a) {
  if (!a.nz) return a;
  TM<V, P> o;
  double n = 0;
  for (int k = 0; k < o.N; k++) {
    o.c[k] = s * a.c[k];
    n += ab(o.c[k]);
  }
  o.r = (ab(s) * a.r + E8 * n) * G + TINY;
  o.nz = true;
  return o;
}
TV TM<V, P> operator*(const B &s, const TM<V, P> &a) {
  if (!a.nz) return a;
  TM<V, P> o = s.m * a;
  o.r = (o.r + s.r * a.mag()) * G + TINY;
  return o;
}
TV TM<V, P> operator+(double s, const TM<V, P> &a) {
  TM<V, P> o = a;
  o.c[0] = s + a.c[0];
  o.r = (a.r + E8 * ab(o.c[0])) * G + TINY;
  o.nz = true;
  return o;
}
TV TM<V, P> operator-(double s, const TM<V, P> &a) { return s + (-a); }
TV TM<V, P> operator-(const TM<V, P> &a, double s) { return (-s) + a; }
TV void fma_(TM<V, P> &s, const TM<V, P> &a, const TM<V, P> &b) {
  if (a.nz && b.nz) s += a * b;
}
TV void fms_(TM<V, P> &s, const TM<V, P> &a, const TM<V, P> &b) {
  if (a.nz && b.nz) s -= a * b;
}
// 1/a and sqrt(a): a = m(1+w), |w|<=e<1 ; series to order P, remainders e^{P+1}/(1-e) and (e/... )^{P+1} bounds
TV TM<V, P> relpart(const TM<V, P> &a, double &e) {
  TM<V, P> w = inv(B(a.c[0])) * a;
  w = w - 1.0;
  w.r = (w.r + ab(w.c[0])) * G;
  w.c[0] = 0;
  e = w.dev();
  return w;
}
TV TM<V, P> inv(const TM<V, P> &a) {
  typedef TM<V, P> T;
  double e;
  T w = relpart(a, e);
  if (!(e < 0.5) || !a.nz) {
    T o(0.0);
    o.r = INFINITY;
    o.nz = true;
    bad = true;
    return o;
  }
  T s = 1.0 - w;
  for (int k = 2; k <= P; k++) s = 1.0 - w * s;
  double t = e * G;
  for (int k = 1; k <= P; k++) t *= e * G;
  s.r = (s.r + t / (1 - e) * G) * G;
  return inv(B(a.c[0])) * s;
}
TV TM<V, P> sqrt(const TM<V, P> &a) {
  typedef TM<V, P> T;
  double e;
  T w = relpart(a, e);
  if (!(e < 0.5) || !(a.c[0] > 0)) {
    T o(0.0);
    o.r = INFINITY;
    o.nz = true;
    bad = true;
    return o;
  }
  static const double b[6] = {1, 0.5, -0.125, 0.0625, -0.0390625, 0.02734375};
  static_assert(P <= 5, "order");
  T s(b[P]);
  for (int k = P - 1; k >= 0; k--) s = b[k] + w * s;
  double t = e * G;
  for (int k = 1; k <= P; k++) t *= e * G;
  s.r = (s.r + t / (1 - e) * G) * G;
  return sqrt(B(a.c[0])) * s;
} // binomial coefficients decrease and are <=1/2 in modulus
// restriction to the half box u_i = (s+u_i')/2, s=+-1
TV TM<V, P> half(const TM<V, P> &a, int i, double s) {
  typedef TM<V, P> T;
  if (!a.nz) return a;
  T o(0.0);
  for (int k = 0; k < T::N; k++) {
    if (a.c[k] == 0) continue;
    int p = T::I.e[k][i], e[3] = {T::I.e[k][0], T::I.e[k][1], T::I.e[k][2]};
    double f = a.c[k] * std::ldexp(1.0, -p);
    for (int j = 0; j <= p; j++) {
      e[i] = j;
      double w = cbin(p, j) * (((p - j) & 1) ? s : 1.0);
      o.c[T::I.find(e[0], e[1], e[2])] += f * w;
    }
  }
  o.r = (a.r + E32 * a.mag()) * G + TINY;
  o.nz = true;
  return o;
}
// product with the coordinate m + h u_i (exact numbers)
TV TM<V, P> mulvar(const TM<V, P> &a, double m, double h, int i) {
  typedef TM<V, P> T;
  if (!a.nz) return a;
  static const auto sh = []() {
    struct {
      int k[3][T::N];
    } t;
    for (int i = 0; i < V; i++)
      for (int k = 0; k < T::N; k++) {
        int e[3] = {T::I.e[k][0], T::I.e[k][1], T::I.e[k][2]};
        e[i]++;
        t.k[i][k] = T::I.find(e[0], e[1], e[2]);
      }
    return t;
  }();
  T o;
  double n = 0, s = 0;
  for (int k = 0; k < T::N; k++) {
    o.c[k] = m * a.c[k];
    n += ab(a.c[k]);
  }
  for (int k = 0; k < T::N; k++) {
    int j = sh.k[i][k];
    if (j >= 0) o.c[j] += h * a.c[k];
    else s += ab(a.c[k]);
  }
  double H = ab(h), w = ab(m) + H;
  o.r = (w * a.r + H * s + E32 * (w * n)) * G + TINY;
  o.nz = true;
  return o;
}
