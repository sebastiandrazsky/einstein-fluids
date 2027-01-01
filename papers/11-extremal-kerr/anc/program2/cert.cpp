// Program 2: certificate of the conditions M1 to M16 (CONDITIONS.md) for the shell between Schwarzschild and Kerr.  Modes: selftest, eval, evalr, fuzz, interior, surface, ...
#include "geom.h"
#include <random>
#include <array>
#include <map>
#include <string>
#include <chrono>
#include <cinttypes>
static double now() { return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count(); }
// ---- positivity of a symmetric matrix of Taylor models on [-1,1]^V.
// With any matrix W of doubles, W M(u) W^T = N_0 + sum u_i N_i + E(u).  |E_ij| <= e_ij, spectral norm of E <= rho = maximal row sum of e.
// N_0+sum u_i N_i - rho >= 0 on the cube follows from the corners.  W M W^T > 0 implies M > 0 (a singular W cannot pass the test).
struct Res {
  bool ok;
  int dir;
  bool split;
}; // dir: suggested direction; split: halving the polynomial can help
template <int n, class T> static Res posdef(const T (&M)[n][n]) {
  constexpr int V = T::V;
  Res out{false, -1, false};
  double W[n][n], L[n][n], sc[n];
  std::memset(W, 0, sizeof W);
  std::memset(L, 0, sizeof L);
  for (int i = 0; i < n; i++) {
    if (!(M[i][i].c[0] > 0)) return out;
    sc[i] = 1 / std::sqrt(M[i][i].c[0]);
  }
  for (int j = 0; j < n; j++) {
    double s = M[j][j].c[0] * sc[j] * sc[j];
    for (int k = 0; k < j; k++) s -= L[j][k] * L[j][k];
    if (!(s > 1e-13)) return out;
    L[j][j] = std::sqrt(s);
    for (int i = j + 1; i < n; i++) {
      double r = M[i][j].c[0] * sc[i] * sc[j];
      for (int k = 0; k < j; k++) r -= L[i][k] * L[j][k];
      L[i][j] = r / L[j][j];
    }
  }
  for (int i = 0; i < n; i++) {
    W[i][i] = 1 / L[i][i];
    for (int j = 0; j < i; j++) {
      double s = 0;
      for (int k = j; k < i; k++) s -= L[i][k] * W[k][j];
      W[i][j] = s / L[i][i];
    }
  }
  for (int i = 0; i < n; i++)
    for (int j = 0; j <= i; j++) {
      W[i][j] *= sc[j];
      if (!std::isfinite(W[i][j])) return out;
    }
  double N[T::N][n][n], Aa[n][n], X[n][n], rem[V];
  for (int i = 0; i < n; i++)
    for (int j = 0; j < n; j++) {
      double s = 0;
      for (int k = 0; k < T::N; k++) s += ab(M[i][j].c[k]);
      Aa[i][j] = M[i][j].r + s * 0x1p-46;
      if (!(Aa[i][j] < 1e300)) return out;
    }
  auto cong = [&](auto &&get, auto &&wt, double o[n][n]) {
    double t[n][n];
    for (int i = 0; i < n; i++)
      for (int j = 0; j < n; j++) {
        double s = 0;
        for (int k = 0; k <= i; k++) s += wt(i, k) * get(k, j);
        t[i][j] = s;
      }
    for (int i = 0; i < n; i++)
      for (int j = 0; j <= i; j++) {
        double s = 0;
        for (int k = 0; k <= j; k++) s += t[i][k] * wt(j, k);
        o[i][j] = o[j][i] = s;
      }
  };
  for (int k = 0; k < T::N; k++)
    cong([&](int i, int j) { return M[i][j].c[k]; }, [&](int i, int j) { return W[i][j]; },
         N[k]); // rounding error <= 12u |W||M||W|^T, covered by the 2^-46 above
  cong([&](int i, int j) { return Aa[i][j]; }, [&](int i, int j) { return ab(W[i][j]); }, X);
  double rr = 0, rho = 0;
  for (int a = 0; a < V; a++) rem[a] = 0;
  for (int i = 0; i < n; i++) {
    double q = 0, row = 0;
    for (int j = 0; j < n; j++) {
      q += X[i][j];
      double e = X[i][j] * G;
      for (int k = 1 + V; k < T::N; k++) e += ab(N[k][i][j]);
      row += e;
    }
    rr = std::max(rr, q);
    rho = std::max(rho, row * G);
    if (!(row < 1e300)) return out;
  }
  double lm[V], hi[V];
  for (int a = 0; a < V; a++) lm[a] = hi[a] = 0;
  for (int k = 1; k < T::N; k++) {
    double mx = 0;
    for (int i = 0; i < n; i++) {
      double row = 0;
      for (int j = 0; j < n; j++) row += ab(N[k][i][j]);
      mx = std::max(mx, row);
    }
    if (k <= V) lm[k - 1] = mx;
    else
      for (int a = 0; a < V; a++)
        if (T::I.e[k][a]) {
          rem[a] += mx;
          if (T::I.deg[k] == T::P) hi[a] += mx * T::I.e[k][a];
        }
  }
  out.split = rr < 0.4;
  out.dir = 0;
  for (int a = 0; a < V; a++) {
    double x = out.split ? rem[a] + 0.1 * lm[a] : hi[a], y = out.split ? rem[out.dir] + 0.1 * lm[out.dir] : hi[out.dir];
    if (x > y) out.dir = a;
  }
  if (!(rho < 1)) return out;
  for (int c = 0; c < (1 << V); c++) {
    B Q[n][n];
    for (int i = 0; i < n; i++)
      for (int j = 0; j <= i; j++) {
        B s(N[0][i][j]);
        for (int a = 0; a < V; a++) s = s + B((c >> a & 1) ? N[a + 1][i][j] : -N[a + 1][i][j]);
        if (i == j) s = s - B(rho);
        Q[i][j] = s;
      }
    for (int j = 0; j < n; j++) {
      if (!pos(Q[j][j])) return out;
      B ip = inv(Q[j][j]);
      for (int i = j + 1; i < n; i++) {
        B l = Q[i][j] * ip;
        for (int q = j + 1; q <= i; q++) Q[i][q] = Q[i][q] - l * Q[q][j];
      }
    }
  }
  out.ok = true;
  return out;
}
// lower bound of a scalar on the cube
template <class T> static double lower(const T &f) {
  double d = f.dev();
  return (f.c[0] - d) - E8 * (ab(f.c[0]) + d) - TINY;
}
struct Stat {
  uint64_t evals = 0, leaves = 0, skip = 0, tests = 0;
  double hmin = 1, vol = 0; /* sum of the products of the half widths of the accepted boxes: exact, all are multiples of 2^-50 below 1 */
  double lo[NS];
  Stat() {
    for (double &x : lo) x = 1e300;
  }
};
static double MINH = 0x1p-14;
static int INNER = 5;
struct Point {
  double c[3];
};
// a set of matrix + scalars on a box; test with inner halving of the polynomials
template <int n, int K, class T> struct Bundle {
  T M[n][n], sc[K];
};
template <int V> static bool outside(const double *c, const double *h);
template <> bool outside<3>(const double *, const double *) { return false; }
template <> bool outside<2>(const double *, const double *) { return false; }
// returns true if certified; otherwise dir = direction for the outer bisection
template <int n, int K, class T> static bool inner(const Bundle<n, K, T> &b, const double *c, const double *h, int depth, int &dir, Stat &st, double *lb) {
  constexpr int V = T::V;
  if (outside<V>(c, h)) return true;
  st.tests++;
  int d = -1;
  bool sp = true;
  double l[K];
  for (int k = 0; k < K; k++) {
    const T &f = b.sc[k];
    l[k] = lower(f);
    if (!(l[k] > 0)) {
      if (!(f.c[0] > 0) || !(f.r < 0.4 * f.c[0])) { sp = false; }
      double w[V];
      for (int a = 0; a < V; a++) w[a] = 0;
      for (int i = 1; i < T::N; i++)
        if (sp || T::I.deg[i] == T::P)
          for (int a = 0; a < V; a++)
            if (T::I.e[i][a]) w[a] += ab(f.c[i]) * (sp ? 1 : T::I.e[i][a]);
      d = 0;
      for (int a = 1; a < V; a++)
        if (w[a] > w[d]) d = a;
      break;
    }
  }
  if (d < 0) {
    Res r = posdef<n, T>(b.M);
    if (r.ok) {
      for (int k = 0; k < K; k++) lb[k] = std::min(lb[k], l[k]);
      return true;
    }
    sp = r.split;
    d = r.dir;
    if (d < 0) {
      d = 0;
      for (int a = 1; a < V; a++)
        if (h[a] > h[d]) d = a;
    }
  }
  dir = d;
  if (!sp || depth <= 0) return false;
  double hh[3], cc[3];
  for (int a = 0; a < V; a++) {
    hh[a] = h[a];
    cc[a] = c[a];
  }
  hh[d] *= 0.5;
  for (int s = -1; s <= 1; s += 2) {
    Bundle<n, K, T> q;
    for (int i = 0; i < n; i++)
      for (int j = i; j < n; j++) {
        q.M[i][j] = half(b.M[i][j], d, s);
        if (j != i) q.M[j][i] = q.M[i][j];
      }
    for (int k = 0; k < K; k++) q.sc[k] = half(b.sc[k], d, s);
    cc[d] = c[d] + s * hh[d];
    int d2;
    if (!inner<n, K, T>(q, cc, hh, depth - 1, d2, st, lb)) {
      dir = d;
      return false;
    }
  }
  return true;
}
template <int V, class Ev> struct Driver {
  Ev ev;
  Stat st;
  std::vector<Point> fail;
  size_t maxfail = 20;
  double tprog = now();
  const char *name = "";
  bool box(const double *c, const double *h) {
    if (fail.size() >= maxfail) return false;
    if (outside<V>(c, h)) {
      st.skip++;
      return true;
    }
    st.evals++;
    bad = false;
    int dir = 0;
    for (int a = 1; a < V; a++)
      if (h[a] > h[dir]) dir = a;
    double lb[NS];
    for (double &x : lb) x = 1e300;
    bool ok = false;
    if (ev(c, h)) {
      int d = -1;
      ok = inner<Ev::n, Ev::K, typename Ev::T>(ev.b, c, h, INNER, d, st, lb);
      if (d >= 0 && !ok) dir = d;
    }
    if (ok) {
      for (int a = 0; a < V; a++) REQUIRE((c[a] + h[a]) - c[a] == h[a] && c[a] - (c[a] - h[a]) == h[a]); /* the end points of every accepted box are exact */
      for (int k = 0; k < Ev::K; k++) st.lo[k] = std::min(st.lo[k], lb[k]);
      st.leaves++;
      double w = 1;
      for (int a = 0; a < V; a++) {
        st.hmin = std::min(st.hmin, h[a]);
        w *= h[a];
      }
      st.vol += w;
      return true;
    }
    if (!(h[dir] > MINH))
      for (int a = 0; a < V; a++)
        if (h[a] > h[dir]) dir = a;
    if (!(h[dir] > MINH)) {
      Point p{{c[0], c[1], V == 3 ? c[2] : 0}};
      fail.push_back(p);
      return false;
    }
    double hh[3], cc[3];
    for (int a = 0; a < V; a++) {
      hh[a] = h[a];
      cc[a] = c[a];
    }
    hh[dir] *= 0.5;
    REQUIRE(hh[dir] > 0);
    bool r = true;
    for (int s = -1; s <= 1; s += 2) {
      cc[dir] = c[dir] + s * hh[dir];
      r = box(cc, hh) && r;
    }
    return r;
  }
};
struct EvI {
  static constexpr int n = 5, K = NI;
  typedef T3 T;
  const Sol *s;
  int ch = 0;
  Interior I;
  Bundle<5, NI, T3> b;
  bool operator()(const double *c, const double *h) {
    I.eval(*s, ch, c[0], c[1], c[2], h);
    if (bad) return false;
    for (int i = 0; i < 5; i++)
      for (int j = 0; j < 5; j++) b.M[i][j] = I.M[i][j];
    for (int k = 0; k < NI; k++) b.sc[k] = I.sc[k];
    return true;
  }
};
struct EvS {
  static constexpr int n = 4, K = NS;
  typedef S3 T;
  const Sol *s;
  int side = 0, ch = 0;
  Surface S;
  Bundle<4, NS, S3> b;
  bool operator()(const double *c, const double *h) {
    S.eval(*s, side, ch, c[0], c[1], h);
    if (bad) return false;
    for (int i = 0; i < 3; i++)
      for (int j = 0; j < 3; j++) REQUIRE(meet(S.h[i][j].range(), S.hk[i][j].range()));
    for (int i = 0; i < 4; i++)
      for (int j = 0; j < 4; j++) b.M[i][j] = S.M[i][j];
    for (int k = 0; k < NS; k++) b.sc[k] = S.sc[k];
    return true;
  }
};
template <class D> static void report(const char *name, int part, int parts, const D &s, int ns, double t) {
  std::printf("%s %d/%d %s leaves %" PRIu64 " evals %" PRIu64 " tests %" PRIu64 " hmin %.3g time %.1f lower", name, part, parts, s.fail.empty() ? "OK" : "FAIL",
              s.st.leaves, s.st.evals, s.st.tests, s.st.hmin, t);
  for (int k = 0; k < ns; k++) std::printf(" %.4g", s.st.lo[k]);
  std::printf("\n");
  for (auto &p : s.fail) std::printf("  failpoint %.17g %.17g %.17g\n", p.c[0], p.c[1], p.c[2]);
  std::fflush(stdout);
}
// value of a Taylor model at u, as a ball
template <class T> static B at(const T &f, const double *u) {
  B s(0.0);
  for (int k = 0; k < T::N; k++) {
    B v(f.c[k]);
    for (int a = 0; a < T::V; a++)
      for (int e = 0; e < T::I.e[k][a]; e++) v = v * B(u[a]);
    s = s + v;
  }
  s.r = (s.r + f.r) * G;
  return s;
}
int main(int argc, char **argv) {
  REQUIRE(argc >= 3);
  std::string mode = argv[1];
  static Sol s;
  if (mode != "selftest") s.load(argv[2]);
  auto A = [&](int i) {
    REQUIRE(i < argc);
    return std::atof(argv[i]);
  };
  if (mode == "selftest") {
    std::mt19937_64 g(std::atoi(argv[2]));
    std::uniform_real_distribution<double> u(-1, 1);
    uint64_t n = 0, v = 0;
    for (int it = 0; it < 1000000; it++) {
      double sa = std::ldexp(1.0, int(g() % 40) - 20), sb = std::ldexp(1.0, int(g() % 40) - 20);
      B a(u(g) * sa, ab(u(g)) * sa * 0.5), b(u(g) * sb, ab(u(g)) * sb * 0.5);
      double x = a.m + a.r * u(g) * 0.999999, y = b.m + b.r * u(g) * 0.999999;
      auto ck = [&](const B &o, double e, double er) {
        n++;
        if (!(e >= o.lo() - er && e <= o.hi() + er)) v++;
      };
      double p = x * y;
      ck(a * b, p, ab(std::fma(x, y, -p)));
      ck(a + b, x + y, ab(x + y) * 0x1p-53);
      ck(a - b, x - y, ab(x - y) * 0x1p-53);
      bad = false;
      B i = inv(a);
      if (!bad) ck(i, 1 / x, ab(1 / x) * 0x1p-52);
      bad = false;
      if (a.m - a.r > 0) {
        B r = sqrt(a);
        if (!bad) ck(r, std::sqrt(x), std::sqrt(x) * 0x1p-52);
      }
      B hl = hull(std::min(x, y), std::max(x, y));
      ck(hl, x, 0);
      ck(hl, y, 0);
    }
    for (int it = 0; it < 1000000; it++) {
      double x = u(g), y = u(g), p = x * y, e = std::fma(x, y, -p);
      B o = B(x) * B(y);
      n++;
      if (!(p == o.m && ab(e) <= o.r)) v++;
      double q = x + y, bb = q - x, e2 = (x - (q - bb)) + (y - bb);
      B o2 = B(x) + B(y);
      n++;
      if (!(o2.m == q && ab(e2) <= o2.r)) v++;
    }
    // Taylor models: random expressions evaluated at random points of the cube (long double is not wider on this machine, so balls are used for the reference)
    for (int it = 0; it < 200000; it++) {
      T3 f[4];
      double t[3] = {u(g), u(g), u(g)};
      if (it % 5 == 0) t[int(g() % 3)] = 1;
      B w[4];
      double sz = std::ldexp(1.0, -int(g() % 12));
      for (int k = 0; k < 4; k++) {
        f[k] = T3(u(g));
        for (int i = 1; i < T3::N; i++) f[k].c[i] = u(g) * sz;
        f[k].nz = true;
        f[k].r = 0;
        w[k] = at(f[k], t);
      }
      auto ck = [&](const T3 &h, const B &r) {
        n++;
        if (!meet(at(h, t), r)) v++;
      };
      T3 h = f[0] * f[1] - f[2] * (f[3] + f[0]);
      B r = w[0] * w[1] - w[2] * (w[3] + w[0]);
      ck(h, r);
      bad = false;
      T3 i = inv(f[1]);
      if (!bad) ck(i * f[2], inv(w[1]) * w[2]);
      bad = false;
      T3 q = sqrt(f[3] * f[3]);
      if (!bad) ck(q, sqrt(w[3] * w[3]));
      int ax = int(g() % 3);
      double sg = t[ax] > 0 ? 1 : -1, t2[3] = {t[0], t[1], t[2]};
      t2[ax] = 2 * t[ax] - sg;
      n++;
      if (!meet(at(half(h, ax, sg), t2), r)) v++;
      ck(mulvar(h, 0.3, 0.25, ax), B(0.3) * r + B(0.25) * (B(t[ax]) * r));
    }
    std::printf("selftest checks %" PRIu64 " violations %" PRIu64 "\n", n, v);
    return v != 0;
  }
  if (mode == "negradius") {
    B b(1.0, -1e-3);
    std::printf("negative radius accepted %g\n", b.r);
    return 0;
  } // must abort
  if (mode == "neghull") {
    B b = hull(1.0, 0.5);
    std::printf("reversed interval accepted %g\n", b.r);
    return 0;
  } // must abort
  if (mode == "eval") { // stdin: "I chart t u p" or "S side chart t p"; every value followed by its radius
    char c;
    double z[3] = {0, 0, 0};
    static Interior I;
    static Surface S;
    while (std::scanf(" %c", &c) == 1) {
      bad = false;
      double p[3];
      int ch, sd;
      auto out = [&](const auto &d) { std::printf(" %.17g %.3g", d.c[0], d.range().r + std::fabs(d.range().m - d.c[0])); };
      if (c == 'I') {
        REQUIRE(std::scanf("%d %lf %lf %lf", &ch, p, p + 1, p + 2) == 4);
        I.eval(s, ch, p[0], p[1], p[2], z);
        std::printf("I");
        for (int a = 0; a < 4; a++)
          for (int b = a; b < 4; b++) out(I.g[a][b]);
        for (int a = 0; a < 5; a++)
          for (int b = a; b < 5; b++) out(I.M[a][b]);
        for (int k = 0; k < NI; k++) out(I.sc[k]);
      } else {
        REQUIRE(std::scanf("%d %d %lf %lf", &sd, &ch, p, p + 1) == 4);
        S.eval(s, sd, ch, p[0], p[1], z);
        std::printf("S");
        for (auto *m : {S.h, S.hk, S.Km, S.Kp})
          for (int a = 0; a < 3; a++)
            for (int b = a; b < 3; b++) out(m[a][b]);
        for (int a = 0; a < 4; a++)
          for (int b = a; b < 4; b++) out(S.M[a][b]);
        for (int k = 0; k < NS; k++) out(S.sc[k]);
        out(S.nv);
      }
      std::printf(" %d\n", int(bad));
    }
    return 0;
  }
  if (mode == "fuzz") { // file N seed hmax: at random points of random boxes the thin value must lie in the enclosure; accepted boxes contain no violation
    int N = std::atoi(argv[3]);
    std::mt19937_64 g(std::atoi(argv[4]));
    double hm = A(5);
    std::uniform_real_distribution<double> u(0, 1);
    uint64_t n = 0, v = 0, used = 0, npd = 0, vpd = 0;
    double wd = 0;
    static EvI P, Q;
    static EvS SP, SQ;
    P.s = Q.s = SP.s = SQ.s = &s;
    Stat st;
    double lb[NS];
    int d;
    auto ck = [&](const auto &box, const double *t, const auto &thin) {
      n++;
      B a = at(box, t), b = thin.range();
      if (!meet(a, b)) v++;
      if (ab(b.m) > 1e-3) wd = std::max(wd, box.r / ab(b.m));
    };
    auto R = [&](double x, double k) { return std::ldexp(std::floor(std::ldexp(x, k)), -k); };
    for (int it = 0; it < N; it++) {
      double h[3], c[3], p[3], t[3], z[3] = {0, 0, 0}, wd3[3] = {1, 1, 0.75};
      for (int a = 0; a < 3; a++) {
        h[a] = hm * std::ldexp(1.0, -int(g() % 6));
        h[a] = R(h[a], 24);
        c[a] = R(h[a] + (wd3[a] - 2 * h[a]) * u(g), 20);
        int m = int(g() % 4);
        t[a] = m == 0 ? 1 : (m == 1 ? -1 : R(2 * u(g) - 1, 10));
        p[a] = c[a] + t[a] * h[a];
      } // p exact
      P.ch = Q.ch = int(g() % 2);
      {
        bad = false;
        bool a = Q(c, h);
        bad = false;
        bool b = P(p, z);
        if (a && b) {
          used++;
          for (int i = 0; i < 5; i++)
            for (int j = i; j < 5; j++) ck(Q.b.M[i][j], t, P.b.M[i][j]);
          for (int k = 0; k < NI; k++) ck(Q.I.sc[k], t, P.I.sc[k]);
          if (inner<5, NI, T3>(Q.b, c, h, 3, d, st, lb)) {
            npd++;
            if (!posdef<5, T3>(P.b.M).ok) vpd++;
            for (int k = 0; k < NI; k++)
              if (!(P.b.sc[k].c[0] + P.b.sc[k].r > 0)) vpd++;
          }
        }
      }
      double h2[2] = {h[0], h[2]}, c2[2] = {c[0], c[2]}, p2[2] = {p[0], p[2]}, t2[2] = {t[0], t[2]};
      SP.ch = SQ.ch = int(g() % 2);
      SP.side = SQ.side = int(g() % 2);
      bad = false;
      bool a = SQ(c2, h2);
      bad = false;
      bool b = SP(p2, z);
      if (a && b) {
        used++;
        for (int i = 0; i < 4; i++)
          for (int j = i; j < 4; j++) ck(SQ.b.M[i][j], t2, SP.b.M[i][j]);
        for (int k = 0; k < NS; k++) ck(SQ.b.sc[k], t2, SP.b.sc[k]);
        if (inner<4, NS, S3>(SQ.b, c2, h2, 3, d, st, lb)) {
          npd++;
          if (!posdef<4, S3>(SP.b.M).ok) vpd++;
          for (int k = 0; k < NS; k++)
            if (!(SP.b.sc[k].c[0] + SP.b.sc[k].r > 0)) vpd++;
        }
      }
    }
    std::printf("fuzz evaluated boxes %" PRIu64 " checks %" PRIu64 " violations %" PRIu64 " accepted boxes %" PRIu64 " with violation %" PRIu64
                " largest relative remainder %.3g\n",
                used, n, v, npd, vpd, wd);
    return v || vpd || !used;
  }
  if (mode == "diag") {
    int ch = std::atoi(argv[3]);
    double c[3] = {A(4), A(5), A(6)};
    static EvI E;
    E.s = &s;
    E.ch = ch;
    double h0[3] = {0x1p-7, 0x1p-7, 0x1p-7};
    double T = now();
    for (int k = 0; k < 300; k++) E.I.eval(s, ch, c[0], c[1], c[2], h0, false);
    double t1 = (now() - T);
    T = now();
    for (int k = 0; k < 300; k++) E.I.eval(s, ch, c[0], c[1], c[2], h0, true);
    double t2 = now() - T;
    E(c, h0);
    T = now();
    volatile int q = 0;
    for (int k = 0; k < 300; k++) q = q + posdef<5, T3>(E.b.M).ok;
    std::printf("time evaluation %.1f us (base cached %.1f us), test %.1f us\n", t1 * 1e6 / 300, t2 * 1e6 / 300, (now() - T) * 1e6 / 300);
    for (int k = 3; k <= 10; k++) {
      double h[3] = {std::ldexp(1.0, -k), std::ldexp(1.0, -k), std::ldexp(1.0, -k)};
      bad = false;
      bool e = E(c, h);
      Res r = posdef<5, T3>(E.b.M);
      double w = 0;
      for (int a = 0; a < 5; a++)
        for (int b = 0; b < 5; b++) w = std::max(w, E.b.M[a][b].r / std::sqrt(ab(E.b.M[a][a].c[0] * E.b.M[b][b].c[0])));
      double wg = 0;
      for (int a = 0; a < 4; a++)
        for (int b = 0; b < 4; b++) wg = std::max(wg, E.I.g[a][b].r / (1 + ab(E.I.g[a][b].c[0])));
      Stat st;
      double lb[NS];
      int d = -1;
      bool in = e && inner<5, NI, T3>(E.b, c, h, 8, d, st, lb);
      std::printf("h 2^-%d eval %d posdef %d split %d dir %d remainder M %.3g g %.3g | with inner halving %d tests %d | scalars", k, int(e), int(r.ok),
                  int(r.split), r.dir, w, wg, int(in), int(st.tests));
      for (int i = 0; i < NI; i++) std::printf(" %.2g/%.2g", lower(E.b.sc[i]), E.b.sc[i].c[0]);
      std::printf("\n");
    }
    return 0;
  }
  // ---- global conditions
  static Interior IM;
  IM.metriconly = true;
  auto low = [&](const auto &f) { return lower(f); };
  auto metric = [&](int ch, const double *c, const double *h) {
    bad = false;
    IM.eval(s, ch, c[0], c[1], c[2], h);
    return !bad;
  };
  // generic adaptive cover of a box by bisection of the relatively widest side; f(c,h,lo) tests one box
  auto cover = [&](auto &&f, const double c0[3], const double h0[3], int nlo, double *lo, uint64_t &nb, double &hmin, double hstop, double *fp) -> bool {
    double vol = 0;
    auto pr = [&](const double *h) {
      double w = 1;
      for (int a = 0; a < 3; a++)
        if (h0[a] > 0) w *= h[a];
      return w;
    };
    std::vector<std::array<double, 6>> st;
    st.push_back({c0[0], c0[1], c0[2], h0[0], h0[1], h0[2]});
    while (!st.empty()) {
      auto k = st.back();
      st.pop_back();
      nb++;
      double l[12];
      for (int a = 0; a < 3; a++) REQUIRE(h0[a] == 0 || ((k[a] + k[3 + a]) - k[a] == k[3 + a] && k[a] - (k[a] - k[3 + a]) == k[3 + a]));
      int d = -1;
      if (f(&k[0], &k[3], l, d)) {
        for (int i = 0; i < nlo; i++) lo[i] = std::min(lo[i], l[i]);
        for (int a = 0; a < 3; a++)
          if (h0[a] > 0) hmin = std::min(hmin, k[3 + a]);
        vol += pr(&k[3]);
        continue;
      }
      if (d < 0 || !(k[3 + d] > hstop)) {
        d = -1;
        for (int a = 0; a < 3; a++)
          if (k[3 + a] > hstop && (d < 0 || k[3 + a] * h0[d] > k[3 + d] * h0[a])) d = a;
      }
      if (d < 0) {
        for (int a = 0; a < 3; a++) fp[a] = k[a];
        return false;
      }
      k[3 + d] *= 0.5;
      auto q = k;
      k[d] -= k[3 + d];
      q[d] += q[3 + d];
      st.push_back(k);
      st.push_back(q);
    }
    REQUIRE(vol == pr(h0)); /* exact: the accepted boxes fill the domain */
    return true;
  };
  auto widest = [&](const auto &f) {
    typedef std::decay_t<decltype(f)> F;
    double w[3] = {0, 0, 0};
    for (int i = 1; i < F::N; i++)
      for (int a = 0; a < F::V; a++)
        if (F::I.e[i][a]) w[a] += ab(f.c[i]) * F::I.e[i][a];
    int d = 0;
    for (int a = 1; a < 3; a++)
      if (w[a] > w[d]) d = a;
    return d;
  };
  auto testsc = [&](const auto *sc, int n, double *l, int &d) -> bool {
    for (int i = 0; i < n; i++) {
      l[i] = low(sc[i]);
      if (!(l[i] > 0)) {
        d = widest(sc[i]);
        return false;
      }
    }
    return true;
  };
  static Leaf LF;
  static Vac VC;
  auto fleaf = [&](int ch) {
    return [&, ch](const double *c, const double *h, double *l, int &d) -> bool {
      if (!metric(ch, c, h)) return false;
      if (!LF.eval(IM)) return false;
      return testsc(LF.sc, 5, l, d);
    };
  };
  auto fvac = [&](int side, int ch) {
    return [&, side, ch](const double *c, const double *h, double *l, int &d) -> bool {
      bad = false;
      if (!VC.eval(s, side, ch, c[0], c[1], c[2], h)) return false;
      return testsc(VC.sc, 7, l, d);
    };
  };
  if (mode ==
      "thin") { // stdin: "B chart t u p" expansion of the leaf; "X side chart t e p" of a sphere in the vacuum; "V chart t u p" speed dl/dt ; value and radius
    char k;
    double z[3] = {0, 0, 0};
    if (argc > 4) {
      VC.rbar = B(A(3));
      VC.vbar = B(A(4));
    }
    while (std::scanf(" %c", &k) == 1) {
      int sd = 0, ch;
      double p[3];
      if (k == 'X') REQUIRE(std::scanf("%d", &sd) == 1);
      REQUIRE(std::scanf("%d %lf %lf %lf", &ch, p, p + 1, p + 2) == 4);
      bad = false;
      GT r(1e200), q(1.0);
      if (k == 'X') {
        if (VC.eval(s, sd, ch, p[0], p[1], p[2], z)) {
          r = VC.sc[4] * inv(VC.sc[3]);
          q = VC.sc[0];
        }
      } else if (metric(ch, p, z)) {
        if (k == 'B' && LF.eval(IM)) {
          r = LF.sc[4] * inv(LF.sc[3]);
          q = LF.sc[0];
        }
        if (k == 'V') speed(IM, r);
      }
      std::printf("%.17g %.3g %.17g %.3g\n", r.c[0], r.range().r + ab(r.range().m - r.c[0]), q.c[0], q.range().r + ab(q.range().m - q.c[0]));
    }
    return 0;
  }

  // r on a surface: range of d_t^k r on boxes in (t,c)
  auto surf = [&](int side, const B &t, const B &q, int dt) {
    Loc L;
    B c[3] = {B(t.m), B(0.0), B(q.m)};
    L.set(s.S[side].emb[0], c);
    return rangecoef(L, dt, 0, t.r, q.r);
  };
  // F(t,c)>0 on [t0,t1]x[q0,q1] by bisection; all numbers dyadic, checked to be exact
  auto test2 = [&](auto &&f, double t0, double t1, double q0, double q1, double &lo) -> bool {
    std::vector<std::array<double, 4>> st;
    double ct = 0.5 * (t0 + t1), ht = 0.5 * (t1 - t0), cq = 0.5 * (q0 + q1), hq = 0.5 * (q1 - q0);
    REQUIRE(ct - ht == t0 && ct + ht == t1 && cq - hq == q0 && cq + hq == q1);
    st.push_back({ct, ht, cq, hq});
    lo = 1e300;
    while (!st.empty()) {
      auto k = st.back();
      st.pop_back();
      B v = f(B(k[0], k[1]), B(k[2], k[3]));
      if (pos(v)) {
        lo = std::min(lo, v.lo());
        continue;
      }
      int d = k[1] >= k[3] ? 1 : 3;
      if (k[d] == 0) d = 4 - d;
      if (!(k[d] > 0x1p-22)) return false;
      k[d] *= 0.5;
      auto k2 = k;
      k[d - 1] -= k[d];
      k2[d - 1] += k2[d];
      REQUIRE((k[d - 1] + k[d]) - k[d - 1] == k[d] && k[d - 1] + k[d] == k2[d - 1] - k2[d]);
      st.push_back(k);
      st.push_back(k2);
    }
    return true;
  };
  const B aK = s.S[0].a;
  bool exact1 = aK.m == 1 && aK.r == 0;
  B rp(1.0);
  if (mode == "times" || mode == "signal") {
    REQUIRE(aK.hi() < 1 || exact1);
    if (!exact1) {
      rp = B(1.0) + sqrt(B(1.0) - aK * aK);
      REQUIRE(!bad);
    }
  }
  B rs = 2.0 * s.S[1].M; // horizons r_+ and 2m
  if (mode == "times") {
    double lo;
    const int N = 1024;
    const char *nm[2] = {"outer", "inner"};
    int rc = 0;
    double tm[2][2];
    for (int sd = 0; sd < 2; sd++) {
      B H = sd ? rs : rp;
      double t1 = 0, t2 = 1;
      for (int k = 0; k < N; k++) {
        if (!test2([&](const B &t, const B &q) { return surf(sd, t, q, 0) - H; }, k / double(N), (k + 1) / double(N), 0, 1, lo)) break;
        t1 = (k + 1) / double(N);
      }
      for (int k = N - 1; k >= 0; k--) {
        if (!test2([&](const B &t, const B &q) { return H - surf(sd, t, q, 0); }, k / double(N), (k + 1) / double(N), 0, 1, lo)) break;
        t2 = k / double(N);
      }
      tm[sd][0] = t1;
      tm[sd][1] = t2;
      bool y = test2([&](const B &t, const B &q) { return surf(sd, t, q, 0); }, 0, 1, 0, 1, lo);
      rc |= !y;
      double e1 = 0;
      for (int k = 0; k < N; k++) {
        double z;
        if (!test2([&](const B &t, const B &q) { return -surf(sd, t, q, 1); }, k / double(N), (k + 1) / double(N), 0, 1, z)) break;
        e1 = (k + 1) / double(N);
      }
      std::printf("%s surface: horizon r_h=%.15g; r>r_h certified for tau<=%.10g, r<r_h for tau>=%.10g; r>=%.5g>0 for all tau: %s; d_tau r<0 for tau<=%.10g\n",
                  nm[sd], H.m, t1, t2, lo, y ? "OK" : "FAIL", e1);
      if (!(t1 > 0 && t2 < 1 && t1 <= t2)) rc = 1;
      static Surface S;
      double tv = 0;
      for (int k = 0; k < 256; k++) {
        bool all = true;
        for (int ch = 0; ch < 2 && all; ch++) {
          std::vector<std::array<double, 4>> st;
          st.push_back({(k + 0.5) / 256, 0.5 / 256, 0.375, 0.375});
          while (!st.empty() && all) {
            auto u = st.back();
            st.pop_back();
            double h[2] = {u[1], u[3]};
            bad = false;
            S.eval(s, sd, ch, u[0], u[2], h);
            if (!bad && lower(S.nv) > 0) continue;
            int d = u[1] * 2 > u[3] ? 1 : 3;
            if (u[d] < 0x1p-12) {
              all = false;
              break;
            }
            u[d] *= 0.5;
            auto u2 = u;
            u[d - 1] -= u[d];
            u2[d - 1] += u2[d];
            st.push_back(u);
            st.push_back(u2);
          }
        }
        if (!all) break;
        tv = (k + 1) / 256.0;
      }
      std::printf("%s surface: r decreases with v at fixed angles (of Kerr) certified for tau<=%.10g\n", nm[sd], tv);
    }
    auto rng = [&](int sd, double t, int kind) {
      B o(0.0);
      double lo = 1e300, hi = -1e300;
      Loc L[2];
      for (int i = 0; i < 256; i++) {
        B c[3] = {B(t), B(0.0), B((i + 0.5) / 256)};
        B x[2];
        for (int f = 0; f < 2; f++) {
          L[f].set(s.S[sd].emb[f], c);
          x[f] = rangecoef(L[f], 0, 0, 0.0, 0.5 / 256);
        }
        B y = kind == 0 ? x[0] : (kind == 1 ? x[1] : x[1] - x[0]);
        lo = std::min(lo, y.lo());
        hi = std::max(hi, y.hi());
      }
      (void)o;
      return std::array<double, 2>{lo, hi};
    };
    double tl[6] = {0, tm[1][0], tm[1][1], tm[0][0], tm[0][1], 1};
    for (int sd = 0; sd < 2; sd++)
      for (double t : tl) {
        auto r = rng(sd, t, 0), v = rng(sd, t, 1), w = rng(sd, t, 2);
        std::printf("  %s tau %.10g: r in [%.6f,%.6f] v in [%.6f,%.6f] v-r in [%.6f,%.6f]\n", nm[sd], t, r[0], r[1], v[0], v[1], w[0], w[1]);
      }
    double T1 = rng(0, tm[0][1], 2)[1], T2 = rng(0, 1, 2)[0];
    std::printf(
        "order of the times (not needed for the theorem): max of v-r where the outer surface has just passed r_+ : %.6f < min of v-r at tau=1: %.6f : %s\n", T1,
        T2, T1 < T2 ? "yes" : "no");
    std::printf("times %s\n", rc ? "FAIL" : "OK");
    return rc;
  }
  // constants chosen by hand (exact rationals, enclosed): star surface v=vstar(r)=vs-4m[F(sqrt(r/2m))-F(1)], F(x)=x^3/3-x^2/2+x-ln(1+x); U=v-2r-4m ln(r/2m-1)
  const B Mi = s.S[1].M, m2 = 2.0 * Mi, m4 = 4.0 * Mi;
  auto Fs = [&](const B &x) {
    B x2 = x * x;
    return x2 * x * inv(B(3.0)) - 0.5 * x2 + x - lnB(B(1.0) + x);
  };
  auto vstar = [&](const B &r) { return s.vs - m4 * (Fs(sqrt(r * inv(m2))) - Fs(B(1.0))); };
  auto Uf = [&](const B &v, const B &r) { return v - 2.0 * r - m4 * lnB(r * inv(m2) - B(1.0)); };
  if (mode == "expansion") { // file [kmax]: M12 at tau=0 and tau=taub; then for slabs [k/64,(k+1)/64] in tau (more than needed)
    REQUIRE(s.taub > 0 && s.taub < 1);
    int kmax = argc > 3 ? std::atoi(argv[3]) : 0;
    const char *nm[3] = {"(s) leaves of the shell", "(o) spheres and slice in the Kerr region", "(i) spheres and slice in the gap"};
    const char *lab[3] = {"-g^{tt},disc,h22,det,exp*det", "-N.N,disc,dth,det,exp*det", "-N.N,disc,dth,det,exp*det,-d_e r,r-2m"};
    int nl[3] = {5, 5, 7};
    int rc = 0;
    auto run = [&](int f, double t, double ht, double *lo, uint64_t &nb, double &hmin, double *fp) -> bool {
      bool ok = true;
      for (int ch = 0; ch < 2 && ok; ch++) {
        double c[3] = {t, 0.5, 0.375}, h[3] = {ht, 0.5, 0.375};
        ok = f == 0 ? cover(fleaf(ch), c, h, 5, lo, nb, hmin, 0x1p-11, fp) : cover(fvac(f - 1, ch), c, h, 7, lo, nb, hmin, 0x1p-11, fp);
      }
      return ok;
    };
    for (int w = 0; w < 2; w++)
      for (int f = 0; f < 3; f++) {
        double t = w ? s.taub : 0, T = now(), lo[12], hmin = 1, fp[3] = {0, 0, 0};
        uint64_t nb = 0;
        for (double &x : lo) x = 1e300;
        bad = false;
        VC.rbar = w ? s.rc : s.ra;
        VC.vbar = w ? s.vc : vstar(s.ra);
        bool ok = !bad && run(f, t, 0, lo, nb, hmin, fp);
        rc |= !ok;
        std::printf("M12 tau=%.10g %s: %s boxes %" PRIu64 " hmin %.3g time %.1f; lower bounds (%s):", t, nm[f], ok ? "OK" : "FAIL", nb, hmin, now() - T,
                    lab[f]);
        if (ok)
          for (int i = 0; i < nl[f]; i++) std::printf(" %.4g", lo[i]);
        else std::printf(" near second %.5g p %.5g", fp[1], fp[2]);
        std::printf("\n");
        std::fflush(stdout);
      }
    for (int f = 0; f < 2 && kmax > 0; f++) {
      double T = now(), lo[12], hmin = 1, fp[3] = {0, 0, 0}, upto = 0;
      uint64_t nb = 0;
      for (double &x : lo) x = 1e300;
      int k = 0;
      for (; k < kmax; k++) {
        double l2[12];
        for (double &x : l2) x = 1e300;
        if (!run(f, (k + 0.5) / 64, 0.5 / 64, l2, nb, hmin, fp)) break;
        for (int i = 0; i < 12; i++) lo[i] = std::min(lo[i], l2[i]);
        upto = (k + 1) / 64.0;
      }
      std::printf("more than needed: %s: positive for all 0<=tau<=%.10g, boxes %" PRIu64 " time %.1f; lower bounds:", nm[f], upto, nb, now() - T);
      for (int i = 0; i < nl[f]; i++) std::printf(" %.4g", lo[i]);
      if (k < kmax) std::printf("; next slab not certified near tau %.5g second %.4g p %.4g", fp[0], fp[1], fp[2]);
      std::printf("\n");
      std::fflush(stdout);
    }
    std::printf("expansion %s\n", rc ? "FAIL" : "OK");
    return rc;
  }
  static Bf F;
  auto bsc = [&](int sd, const double *c, const double *h, S3 *sc) -> bool { // quantities of M6 to M10 on a box in (tau,c); outer 8, inner 9
    typedef S3 T;
    bad = false;
    F.eval(s, sd, c[0], c[1], h[0], h[1]);
    const T &R = F.f[0][0], &Rt = F.f[0][1], &Rc = F.f[0][2], &V = F.f[1][0], &Vt = F.f[1][1], &Vc = F.f[1][2];
    T q = F.c * (1.0 - F.c), Z2 = F.Z * F.Z;
    sc[0] = F.Z;
    sc[1] = F.Y;
    sc[3] = F.D(Vt, Vc);
    if (sd == 0) {
      T i2 = inv(R * R), wt = Vt - Rt, wc = Vc - Rc, ht = wt - Rt * i2, hc = wc - Rc * i2;
      sc[2] = R - 0.75;
      sc[4] = F.D(wt, wc);
      sc[5] = F.D(ht, hc);
      sc[6] = -F.D(Rt, Rc);
      sc[7] = (8.0 - (1.0 - F.c) * F.Y) * Z2 - 4.0 * ((q * F.Y) * (hc * hc));
    } else {
      T Rm = R - T(Mi), i2 = inv(Rm * Rm), mm = T(0.5 * (Mi * Mi)), ht = Vt - Rt - mm * (Rt * i2), hc = Vc - Rc - mm * (Rc * i2);
      static Bf F1;
      F1.eval(s, 1, c[0], 0.5, h[0], 0.0);
      T what = V - R + mm * inv(Rm), w1 = F1.f[1][0] - F1.f[0][0] + mm * inv(F1.f[0][0] - T(Mi)), df = what - w1;
      sc[2] = Rm;
      sc[4] = F.D(ht, hc);
      sc[5] = -F.D(Rt, Rc);
      sc[6] = T(Mi * Mi) * Z2 - 4.0 * ((q * F.Y) * (hc * hc));
      sc[7] = T(0.5 * Mi) - df;
      sc[8] = T(0.5 * Mi) + df;
    }
    return !bad;
  };
  if (mode == "fuzzg") { // file N seed: random boxes and points for the functions of the global conditions
    VC.rbar = s.rc;
    VC.vbar = s.vc;
    int N = std::atoi(argv[3]);
    std::mt19937_64 gen(std::atoi(argv[4]));
    std::uniform_real_distribution<double> un(0, 1);
    uint64_t n[4] = {0, 0, 0, 0}, v = 0;
    double z[3] = {0, 0, 0};
    auto R = [&](double x, double k) { return std::ldexp(std::floor(std::ldexp(x, k)), -k); };
    for (int it = 0; it < N; it++) {
      double hm = std::pow(10, -1.2 - 1.8 * un(gen)), h[3], c[3], wd[3] = {1, 1, .75};
      for (int a = 0; a < 3; a++) {
        h[a] = R(hm * (.1 + .9 * un(gen)), 30);
        c[a] = R(h[a] + (wd[a] - 2 * h[a]) * un(gen), 24);
      }
      int ch = int(gen() % 2), kind = int(gen() % 4);
      GT box[7], th[7];
      int nn = 0;
      auto ev = [&](const double *c, const double *h, GT *o) -> bool {
        bad = false;
        if (kind == 0) {
          if (!metric(ch, c, h) || !LF.eval(IM)) return false;
          for (int i = 0; i < 5; i++) o[i] = LF.sc[i];
          nn = 5;
        } else if (kind < 3) {
          if (!VC.eval(s, kind - 1, ch, c[0], c[1], c[2], h)) return false;
          for (int i = 0; i < 7; i++) o[i] = VC.sc[i];
          nn = 7;
        } else {
          if (!metric(ch, c, h) || !speed(IM, o[0])) return false;
          nn = 1;
        }
        return true;
      };
      if (!ev(c, h, box)) continue;
      for (int r = 0; r < 3; r++) {
        double t[3], p[3];
        for (int a = 0; a < 3; a++) {
          t[a] = R(2 * un(gen) - 1, 10);
          if (gen() % 4 == 0) t[a] = (gen() & 1) ? 1 : -1;
          p[a] = c[a] + t[a] * h[a];
        }
        if (!ev(p, z, th)) {
          v++;
          continue;
        }
        for (int i = 0; i < nn; i++) {
          n[kind]++;
          if (!meet(at(box[i], t), th[i].range())) v++;
        }
      }
    }
    uint64_t nq = 0;
    for (int it = 0; it < N; it++) {
      double hm = std::pow(10, -1.2 - 1.8 * un(gen)), h[3] = {0, 0, 0}, c[3] = {0, 0, 0};
      for (int a = 0; a < 2; a++) {
        h[a] = R(hm * (.1 + .9 * un(gen)), 30);
        c[a] = R(h[a] + (1 - 2 * h[a]) * un(gen), 24);
      }
      int sd = int(gen() % 2);
      S3 bx[9], th[9];
      if (!bsc(sd, c, h, bx)) continue;
      for (int r = 0; r < 3; r++) {
        double t[2], p[3] = {0, 0, 0};
        for (int a = 0; a < 2; a++) {
          t[a] = R(2 * un(gen) - 1, 10);
          if (gen() % 4 == 0) t[a] = (gen() & 1) ? 1 : -1;
          p[a] = c[a] + t[a] * h[a];
        }
        if (!bsc(sd, p, z, th)) {
          v++;
          continue;
        }
        for (int i = 0; i < (sd ? 9 : 8); i++) {
          nq++;
          if (!meet(at(bx[i], t), th[i].range())) v++;
        }
      }
    }
    std::printf("fuzzg checks: leaves %" PRIu64 " Kerr region %" PRIu64 " gap %" PRIu64 " speed %" PRIu64 " boundary functions %" PRIu64 " violations %" PRIu64
                "\n",
                n[0], n[1], n[2], n[3], nq, v);
    return v || !n[0] || !n[1] || !n[2] || !n[3] || !nq;
  }
  if (mode == "thinq") {
    int sd;
    double c[3] = {0, 0, 0}, z[3] = {0, 0, 0};
    while (std::scanf("%d %lf %lf", &sd, c, c + 1) == 3) {
      S3 sc[9];
      REQUIRE(bsc(sd, c, z, sc));
      for (int i = 0; i < (sd ? 9 : 8); i++) std::printf("%.17g %.3g ", sc[i].c[0], sc[i].range().r);
      std::printf("\n");
    }
    B va = vstar(s.ra);
    bad = false;
    for (double r : {1.1, 1.5, 1.9}) {
      B x = vstar(B(r) * m2), y = Uf(B(0.25), B(r) * m2);
      std::printf("%.17g %.3g %.17g %.3g\n", x.m, x.r, y.m, y.r);
    }
    (void)va;
    return 0;
  }
  if (mode == "boundary") {
    int rc = 0;
    const char *nm[2] = {"outer", "inner"};
    const char *lab[2] = {"Z,Y,R-3/4,D V,D w,D what,-D R,M8",
                          "Z,Y,R-m,D V,D what,-D R,M9 gradient,m/2-(what-what(1/2)),m/2+(what-what(1/2))"}; // on [0,1]^2 in (tau,c)
    for (int sd = 0; sd < 2; sd++) {
      double lo[12], hmin = 1, fp[3], c[3] = {0.5, 0.5, 0}, h[3] = {0.5, 0.5, 0};
      for (double &x : lo) x = 1e300;
      uint64_t nb = 0;
      double T = now();
      bool ok = cover(
          [&](const double *c, const double *h, double *l, int &d) -> bool {
            S3 sc[9];
            if (!bsc(sd, c, h, sc)) return false;
            return testsc(sc, sd ? 9 : 8, l, d);
          },
          c, h, sd ? 9 : 8, lo, nb, hmin, 0x1p-14, fp);
      rc |= !ok;
      std::printf("boundary M6 to M10 %s surface: %s boxes %" PRIu64 " hmin %.3g time %.1f; lower bounds (%s):", nm[sd], ok ? "OK" : "FAIL", nb, hmin,
                  now() - T, lab[sd]);
      if (ok)
        for (int i = 0; i < (sd ? 9 : 8); i++) std::printf(" %.4g", lo[i]);
      else std::printf(" near tau %.6g c %.6g", fp[0], fp[1]);
      std::printf("\n");
    }
    {
      double lo;
      auto V = [&](const B &t, const B &q) {
        Loc L;
        B c[3] = {B(t.m), B(0.0), B(q.m)};
        L.set(s.S[1].emb[1], c);
        return rangecoef(L, 0, 0, t.r, q.r);
      };
      auto Ri = [&](const B &t, const B &q) { return surf(1, t, q, 0); };
      auto say = [&](const char *n, bool ok, double l) {
        rc |= !ok;
        std::printf("boundary %s: %s, lower bound %.5g\n", n, ok ? "OK" : "FAIL", ok ? l : -1.0);
      };
      bad = false;
      auto t2 = [&](auto &&f, double a, double b) {
        return test2(
            [&](const B &t, const B &q) {
              bad = false;
              B v = f(t, q);
              if (bad) v.r = INFINITY;
              return v;
            },
            a, b, 0, 1, lo);
      };
      auto one = [&](const char *n, const B &v) {
        bool ok = !bad && pos(v);
        bad = false;
        say(n, ok, v.lo());
      };
      bool y = t2([&](const B &t, const B &q) { return V(t, q) - vstar(Ri(t, q)); }, 0, 1);
      say("M11 V_i-vstar(R_i)>0 on [0,1]^2", y, lo);
      bad = false;
      B va = vstar(s.ra), Ua = Uf(va, s.ra), Uc = Uf(s.vc, s.rc);
      double tb = s.taub;
      std::printf("  constants: taub %.17g vs %.12g ra %.12g va %.12g rc %.12g vc %.12g v1 %.12g ; U(va,ra)=%.8g U(vc,rc)=%.8g\n", tb, s.vs.m, s.ra.m, va.m,
                  s.rc.m, s.vc.m, s.v1.m, Ua.m, Uc.m);
      one("M14 ra-2m>0", s.ra - m2);
      y = t2([&](const B &, const B &q) { return Ri(B(0.0), q) - s.ra; }, 0, 0);
      say("M14 R_i(0,c)-ra>0", y, lo);
      y = t2([&](const B &, const B &q) { return V(B(0.0), q) - va; }, 0, 0);
      say("M14 V_i(0,c)-va>0", y, lo);
      y = t2([&](const B &, const B &q) { return Ua - Uf(V(B(0.0), q), Ri(B(0.0), q)); }, 0, 0);
      say("M14 U(va,ra)-U(V_i,R_i)(0,c)>0", y, lo);
      y = t2([&](const B &t, const B &q) { return Ri(t, q) - m2; }, tb, tb);
      say("M14 R_i(taub,c)-2m>0", y, lo);
      y = t2([&](const B &t, const B &q) { return Uf(V(t, q), Ri(t, q)) - Ua; }, tb, tb);
      say("M14 U(V_i,R_i)(taub,c)-U(va,ra)>0", y, lo);
      one("M15 v1-vs>0", s.v1 - s.vs);
      one("M15 vc-v1>0", s.vc - s.v1);
      one("M15 rc-2m>0", s.rc - m2);
      y = t2([&](const B &t, const B &q) { return V(t, q) - s.vc; }, tb, tb);
      say("M15 V_i(taub,c)-vc>0", y, lo);
      y = t2([&](const B &t, const B &q) { return Ri(t, q) - s.rc; }, tb, tb);
      say("M15 R_i(taub,c)-rc>0", y, lo);
      y = t2([&](const B &t, const B &q) { return Uc - Uf(V(t, q), Ri(t, q)); }, tb, tb);
      say("M15 U(vc,rc)-U(V_i,R_i)(taub,c)>0", y, lo);
      one("M15 2(rc-2m)/(1-2m/rc)-(vc-v1)>0", 2.0 * (s.rc - m2) * inv(B(1.0) - m2 * inv(s.rc)) - (s.vc - s.v1));
      y = t2([&](const B &t, const B &q) { return Ri(t, q) - m2; }, 0, tb);
      say("M16 R_i-2m>0 for 0<=tau<=taub", y, lo);
      one("M6 1-R_o(1,c)>0 (R_o(1,c)=R1)", B(1.0) - surf(0, B(1.0), B(0.5, 0.5), 0));
      one("M6 2m-R_i(1,c)>0 (R_i(1,c)=r1)", m2 - surf(1, B(1.0), B(0.5, 0.5), 0));
    }
    std::printf("boundary %s\n", rc ? "FAIL" : "OK");
    return rc;
  }
  if (mode ==
      "signal") { // file nt nu np (powers of 2).  For every cell of theta: curve theta=const, rotation free, with the largest d|x|/dtau; certified lower solution of du/dtau>=speed
    int nt = std::atoi(argv[3]), nu = std::atoi(argv[4]), np = std::atoi(argv[5]);
    REQUIRE(!(nt & (nt - 1)) && !(nu & (nu - 1)) && !(np & (np - 1)));
    double T = now();
    std::map<int64_t, double> memo;
    auto spd = [&](int ch, int k, int i, int j) {
      int64_t key = (((int64_t(ch) * np + k) * nt + i) * nu + j);
      auto it = memo.find(key);
      if (it != memo.end()) return it->second;
      double c[3] = {(i + 0.5) / nt, (j + 0.5) / nu, 0.75 * (k + 0.5) / np}, h[3] = {0.5 / nt, 0.5 / nu, 0.375 / np}, v = -1;
      GT q;
      if (metric(ch, c, h) && speed(IM, q)) {
        B wb = B(1.0) - s.rb;
        q = (GT(s.rb * inv(wb)) + GT::var(c[1], h[1], 1)) * q;
        if (!bad) v = lower(q);
      }
      memo[key] = v;
      return v;
    };
    auto arrive = [&](int ch, int k, int i0) -> double {
      double l = double(i0) / nt, u = 0;
      int i = i0, j = 0;
      while (i < nt) {
        double C = spd(ch, k, i, j);
        if (!(C > 0)) return 2;
        double e = double(j + 1) / nu, le = double(i + 1) / nt, need = (e - u) / C * (1 + E8) + 0x1p-50;
        if (l + need < le) {
          l = (l + need) * (1 + E8);
          u = e;
          if (++j == nu) return l * (1 + E8);
        } else {
          u = std::min(e, u + std::max(0.0, (le - l) * C * (1 - E8) - 0x1p-50));
          l = le;
          i++;
        }
      }
      return 2;
    };
    // all arrivals at tau<=tmax, and r-r_+>0 on the whole outer surface for 0<=tau<=tmax (then earlier arrivals of faster or other signals are covered too)
    auto arr = [&](int i0, double &mg, double &tmax) -> bool {
      mg = 1e300;
      tmax = 0;
      for (int ch = 0; ch < 2; ch++)
        for (int k = 0; k < np; k++) {
          double ta = arrive(ch, k, i0);
          if (!(ta < 1)) return false;
          tmax = std::max(tmax, ta);
        }
      tmax = std::ldexp(std::ceil(std::ldexp(tmax, 20)), -20);
      return tmax < 1 && test2([&](const B &t, const B &q) { return surf(0, t, q, 0) - rp; }, 0, tmax, 0, 1, mg);
    };
    double mg = 0, tm = 0;
    const bool m13 = argc > 6 &&
                     std::string(argv[6]) ==
                         "m13"; /* m13: only the condition M13 itself (start at taub); the statement for starts at tau=0 is more than M13 asks for */
    bool ok = m13 || arr(0, mg, tm);
    if (!m13)
      std::printf(
          "signal: from every point of tau=0 (body and inner surface) a causal curve arrives at the outer surface at tau<=%.6f, r-r_+>=%.5g on the outer surface up to this time: %s\n",
          tm, mg, ok ? "OK" : "FAIL");
    int a = int(std::ldexp(std::ceil(s.taub * nt), 0)), b = nt;
    double m0 = mg, t0 = tm;
    bool okb = a < nt && arr(a, mg, tm);
    std::printf("M13: curves from the inner surface at tau=%.10g>=taub arrive at tau<=tau_E=%.6f, r-r_+>=%.5g on the whole outer surface for tau<=tau_E : %s\n",
                double(a) / nt, tm, mg, okb ? "OK" : "FAIL");
    (void)m0;
    (void)t0;
    ok = ok && okb;
    while (ok && b - a > 1) {
      int c = (a + b) / 2;
      double m1, t1;
      if (arr(c, m1, t1)) {
        a = c;
        mg = m1;
        tm = t1;
      } else b = c;
    } /* a start (tau,u), tau<=a/nt, is at u>=0 when tau=a/nt or has arrived before, because the largest speed is positive: d_tau is timelike by M5 (scalar 7 of the mode interior); then it stays ahead of the lower solution from (a/nt,0) */
    if (ok) std::printf("signal: the same from every point with tau<=%.10g : arrival at tau<=%.6f, r-r_+>=%.4g\n", double(a) / nt, tm, mg);
    std::printf("signal %s cells %zu time %.1f\n", ok ? "OK" : "FAIL", memo.size(), now() - T);
    return !ok;
  }
  if (mode == "interior" || mode == "surface") { // file part parts nx [t0 t1]
    REQUIRE(argc > 5);
    int part = std::atoi(argv[3]), parts = std::atoi(argv[4]), nx = std::atoi(argv[5]);
    double t0 = argc > 7 ? A(6) : 0, t1 = argc > 7 ? A(7) : 1, w = (t1 - t0) / parts;
    REQUIRE(w > 0 && nx > 0 && part >= 0 && part < parts);
    double a = t0 + part * w, b = part == parts - 1 ? t1 : t0 + (part + 1) * w, c0 = 0.5 * (a + b), h0 = 0.5 * (b - a);
    REQUIRE(h0 > 0 && c0 - h0 == a && c0 + h0 == b && a == t0 + part * w &&
            (t0 != 0 || t1 != 1 || (parts & (parts - 1)) == 0)); /* exact, so neighbouring parts and bisected neighbours meet */
    int rc = 0;
    double hu = 0.5 / nx, hp = 0.375 / nx;
    REQUIRE((2 * nx - 1) * hu + hu == 1 && (2 * nx - 1) * hp + hp == 0.75 && (nx & (nx - 1)) == 0);
    if (mode == "interior")
      for (int ch = 0; ch < 2; ch++) {
        static Driver<3, EvI> D[2];
        D[ch].ev.s = &s;
        D[ch].ev.ch = ch;
        double T = now(), h[3] = {h0, hu, hp};
        for (int j = 0; j < nx; j++)
          for (int i = 0; i < nx; i++) {
            double c[3] = {c0, (2 * i + 1) * hu, (2 * j + 1) * hp};
            D[ch].box(c, h);
          }
        if (D[ch].fail.empty()) REQUIRE(D[ch].st.vol == h[0] * h[1] * h[2] * (nx * nx)); /* the accepted boxes fill the slab */
        report(ch ? "interior1" : "interior0", part, parts, D[ch], NI, now() - T);
        rc |= !D[ch].fail.empty();
      }
    else
      for (int sd = 0; sd < 2; sd++)
        for (int ch = 0; ch < 2; ch++) {
          static Driver<2, EvS> D[4];
          auto &E = D[2 * sd + ch];
          E.ev.s = &s;
          E.ev.ch = ch;
          E.ev.side = sd;
          double T = now(), h[2] = {h0, hp};
          for (int i = 0; i < nx; i++) {
            double c[2] = {c0, (2 * i + 1) * hp};
            E.box(c, h);
          }
          if (E.fail.empty()) REQUIRE(E.st.vol == h[0] * h[1] * nx);
          report(sd ? (ch ? "inner1" : "inner0") : (ch ? "outer1" : "outer0"), part, parts, E, NS, now() - T);
          rc |= !E.fail.empty();
        }
    return rc;
  }
  std::fprintf(stderr, "unknown mode\n");
  return 2;
}
