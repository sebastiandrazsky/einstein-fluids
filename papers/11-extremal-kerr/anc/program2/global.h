// ---- global conditions: expansions of spheres, slices in the two vacuum regions and signals.  Three box variables (t, second variable, p).
typedef T3 GT;
// leaves |x|=const in the slices t=const of the body: outgoing null covector k=dl+mu dt, expansion h^{AB}K_AB with K_AB=-Gamma^c_AB k_c (coordinates 2,3 on the leaf)
struct Leaf {
  GT sc[5]; // 0 -g^{tt}, 1 discriminant, 2 h_22, 3 det h, 4 expansion*det h
  bool eval(const Interior &I) {
    const auto &g = I.g;
    const auto &gi = I.gi;
    const auto &dg = I.dg;
    GT NN = gi[0][0], nN = gi[0][1], nn = gi[1][1], di = nN * nN - NN * nn;
    sc[0] = -NN;
    sc[1] = di;
    if (bad || !(di.c[0] - di.dev() > 0) || !(NN.c[0] + NN.dev() < 0)) return false;
    GT mu = (sqrt(di) - nN) * inv(NN), lu[4];
    for (int a = 0; a < 4; a++) lu[a] = gi[a][1] + mu * gi[a][0];
    auto K = [&](int A, int Bb) {
      GT u(0.0);
      for (int c = 0; c < 4; c++) u += lu[c] * (dg[A][c][Bb] + dg[Bb][c][A] - dg[c][A][Bb]);
      return -0.5 * u;
    };
    GT K22 = K(2, 2), K23 = K(2, 3), K33 = K(3, 3);
    sc[2] = g[2][2];
    sc[3] = g[2][2] * g[3][3] - g[2][3] * g[2][3];
    sc[4] = g[3][3] * K22 - 2.0 * (g[2][3] * K23) + g[2][2] * K33;
    return !bad;
  }
};
// a sphere v=V, r=R, cos th_K=z(1+(1-z^2)m) in Kerr (mass M, parameter A), functions of z=cos theta (J2: entries 0,2,5 = value, d_z, d_z^2), at fixed parameters: outgoing expansion, independent of the slice
struct Sphere {
  GT Y[3][5], n1, n3v, r, t1, r1, v1, gvv, gvr, grr, iS, sc[4]; // sc: 0 discriminant, 1 th_K', 2 det of the metric, 3 expansion*det (positive factors)
  GT ip(const GT *a, const GT *b) const { return (gvv * (a[0] * b[0]) + gvr * (a[0] * b[1] + a[1] * b[0]) + grr * (a[1] * b[1]) + a[2] * b[2]) * iS; }
  bool eval(const J2<GT> &V, const J2<GT> &R, const J2<GT> &m, const GT &E, const GT &A, const GT &x, const GT &z) {
    typedef GT T;
    T z2 = z * z, x2 = x * x;
    J2<T> zJ(0.0), qJ(0.0), one(1.0);
    zJ.c[0] = z;
    zJ.c[2] = T(1.0);
    qJ.c[0] = z2;
    qJ.c[2] = 2.0 * z;
    qJ.c[5] = T(2.0);
    J2<T> sJ = one - qJ, Yj = one - 2.0 * (qJ * m) - qJ * (sJ * (m * m));
    if (!(Yj.c[0].c[0] - Yj.c[0].dev() > 0)) return false;
    J2<T> si = jsqrt(Yj), n3 = zJ * (one + sJ * m);
    T n0(0.0), YY[3][3][5], rY[5];
    n1 = x * si.c[0];
    n3v = n3.c[0];
    for (auto &u : Y)
      for (auto &v : u) v = n0;
    for (auto &u : YY)
      for (auto &v : u)
        for (auto &w : v) w = n0;
    for (auto &u : rY) u = n0;
    const J2<T> *fu[3] = {&V, &R, &n3};
    int po[3] = {0, 1, 4};
    for (int k = 0; k < 3; k++) {
      int a = po[k];
      const T *f = fu[k]->c;
      Y[1][a] = -(x * f[2]);
      YY[1][1][a] = x2 * f[5];
      rY[a] = z * f[2];
    }
    const T *S = si.c;
    Y[1][2] = z * S[0] - x2 * S[2];
    Y[2][3] = S[0];
    YY[1][1][2] = x2 * (x * S[5]) - 2.0 * ((x * z) * S[2]);
    YY[1][2][3] = -(x * S[2]);
    rY[2] = x * S[0] + z * (S[2] * x);
    r1 = Y[1][1];
    v1 = Y[1][0];
    t1 = n3v * Y[1][2] - n1 * Y[1][4];
    r = R.c[0];
    T r2 = r * r, A2 = A * A;
    iS = inv(r2 + A2 * (n3v * n3v));
    gvv = A2 * (n1 * n1);
    gvr = r2 + A2;
    grr = gvr - 2.0 * (E * r);
    T n[3] = {n0, t1, -r1}, N[3] = {t1, -t1, -(v1 - r1)};
    T NN = ip(N, N), nN = ip(n, N), nn = ip(n, n), di = nN * nN - NN * nn;
    sc[0] = di;
    if (bad || !(di.c[0] - di.dev() > 0) || !(NN.c[0] + NN.dev() < 0)) return false;
    T mu = (sqrt(di) - nN) * inv(NN), l[3] = {mu * N[0], n[1] + mu * N[1], n[2] + mu * N[2]}, K[3][3], h[3][3], np;
    kerrform<T>(E, A, r, n1, n3v, Y, YY, rY, l, 1, K, h, np);
    if (bad) return false;
    REQUIRE(meet(np.range(), B(0.0)));
    sc[1] = t1;
    sc[2] = h[1][1] * h[2][2] - h[1][2] * h[1][2];
    sc[3] = h[2][2] * K[1][1] - 2.0 * (h[1][2] * K[1][2]) + h[1][1] * K[2][2];
    return true;
  }
};
// spheres and slices in the vacuum regions that continue the slice t=const of the body.
// outside (side 0): v-r=W(theta_K), r=R/e, 0<=e<=1, W=V-R at the outer surface at time t; by scaling the sphere r=R, v=eW+R in Kerr with mass e and parameter e a.
// inside (side 1): r=(1-e)R+e*rbar, v=(1-e)V+e*vbar, 0<=e<=1: from the inner surface to the round sphere (rbar,vbar)
struct Vac {
  GT sc[7];
  B rbar, vbar; // 0 -N.N of the slice, 1 discriminant, 2 th_K', 3 det, 4 expansion*det, 5 -d_e r, 6 r-2M (side 1; side 0: 1)
  bool eval(const Sol &s, int side, int ch, double t, double e, double p, const double hw[3]) {
    typedef GT T;
    const Side &sd = s.S[side];
    B p0(p), pp = p0 * p0, q0 = ch ? B(1.0) - pp : pp;
    Pow Q(p, hw[2], ch ? -1.0 : 1.0);
    T pv = T::var(p, hw[2], 2), ot = sqrt(1.0 - pv * pv), z = ch ? ot : pv, x = ch ? pv : ot, E = T::var(e, hw[1], 1), z2 = z * z;
    B c[3] = {B(t), B(0.0), q0};
    static const double fc[3] = {1, 1, 2};
    static thread_local Loc Lc;
    if (bad) return false;
    auto jz = [&](const P3 &f) {
      Lc.set(f, c);
      Conv<T> C(Lc, 0, hw[0]);
      auto g = [&](int j) { return fc[j] * C.get(0, j, nullptr, Q, -1, 2); };
      J2<T> r(0.0);
      T fq = g(1);
      r.c[0] = g(0);
      r.c[2] = 2.0 * (z * fq);
      r.c[5] = 2.0 * fq + 4.0 * (z2 * g(2));
      return r;
    };
    J2<T> R = jz(sd.emb[0]), V = jz(sd.emb[1]), m = jz(sd.emb[2]), W = V - R;
    Sphere S;
    sc[5] = sc[6] = T(1.0);
    if (!side) {
      for (int i : {0, 2, 5}) V.c[i] = R.c[i] + E * W.c[i];
      if (!S.eval(V, R, m, E * T(sd.M), E * T(sd.a), x, z)) return false;
      T N[3] = {S.t1, -S.t1, -(S.v1 - S.r1)};
      sc[0] = -S.ip(N, N);
    } else {
      T G = 1.0 - E, dr = T(rbar) - R.c[0], dv = T(vbar) - V.c[0];
      J2<T> r2, v2;
      for (int i : {1, 3, 4}) r2.c[i] = v2.c[i] = T(0.0);
      for (int i : {0, 2, 5}) {
        r2.c[i] = G * R.c[i];
        v2.c[i] = G * V.c[i];
      }
      r2.c[0] += E * T(rbar);
      v2.c[0] += E * T(vbar);
      if (!S.eval(v2, r2, m, T(sd.M), T(sd.a), x, z)) return false;
      T N[3] = {dr * S.t1, -(dv * S.t1), dv * S.r1 - dr * S.v1};
      sc[0] = -S.ip(N, N);
      sc[5] = -dr;
      sc[6] = r2.c[0] - T(2.0 * sd.M);
    } // N annihilates d_e=(dv,dr,0) and d_theta=(v1,r1,t1)
    for (int i = 0; i < 4; i++) sc[1 + i] = S.sc[i];
    return !bad;
  }
};
// largest dl/dt of causal vectors in the span of d_t,d_l,d_2 (rotation): c=(nN+sqrt(di))/NN with the adjugate of the restricted metric (a positive multiple with reversed signs).  d_2 is the rotation about the axis, so theta is fixed
static bool speed(const Interior &I, GT &c) {
  const auto &g = I.g;
  const GT &A = g[0][0], &Bc = g[0][2], &Cc = g[0][1], &D = g[2][2], &E = g[1][2], &F = g[1][1];
  GT a00 = D * F - E * E, a01 = Bc * E - Cc * D, a11 = A * D - Bc * Bc, de = A * a00 - Bc * (Bc * F - Cc * E) + Cc * a01, di = a01 * a01 - a00 * a11;
  auto low = [](const GT &f) { return f.c[0] - f.dev(); };
  if (bad || !(low(-de) > 0) || !(low(D) > 0) || !(low(a00) > 0) || !(low(di) > 0)) return false;
  c = (sqrt(di) + a01) * inv(a00);
  return !bad;
}
// ---- functions of (t,c) on the boundaries, conditions M6 to M11, M14 to M16 of CONDITIONS.md
static B lnpt(double x) {
  REQUIRE(x > 0 && std::isfinite(x));
  int k;
  double y = std::frexp(x, &k);
  if (y < 0.7) {
    y *= 2;
    k--;
  }
  auto ath = [](const B &w) {
    B w2 = w * w, p = w, s = w;
    for (int n = 3; n <= 61; n += 2) {
      p = p * w2;
      s = s + p * inv(B(double(n)));
    }
    double a = w.mag(), t = a;
    REQUIRE(a < 0.5);
    for (int n = 0; n < 62; n++) t = t * a * G;
    s.r = (s.r + t * 2) * G;
    return s;
  }; // atanh, |w|<1/2: remainder <= a^63/(63(1-a^2)) < 2a^63
  B l2 = 2.0 * ath(inv(B(3.0))), ly = 2.0 * ath((B(y) - B(1.0)) * inv(B(y) + B(1.0)));
  return double(k) * l2 + ly;
} // ln 2=2 atanh(1/3), ln y=2 atanh((y-1)/(y+1)), 0.7<=y<1.4
static B lnB(const B &x) {
  if (!(x.lo() > 0)) return fail_();
  B a = lnpt(x.lo()), b = lnpt(x.hi());
  return hull(a.lo(), b.hi());
} // ln is increasing
struct Bf {
  typedef S3 T;
  T f[3][3], c, Z, Y;
  int side; // R,V,mu with value,d_t,d_c
  static void val(const P3 &P, double t, double q, double ht, double hq, T *o) {
    static thread_local Loc L;
    B c[3] = {B(t), B(0.0), B(q)};
    Pow Q(q, hq, 0);
    L.set(P, c);
    for (int i = 0; i < 2; i++) {
      Conv<T> C(L, i, ht);
      for (int j = 0; i + j < 2; j++) o[i ? 1 : (j ? 2 : 0)] = C.get(0, j, nullptr, Q, -1, 1);
    }
  }
  void eval(const Sol &s, int sd, double t, double q, double ht, double hq) {
    side = sd;
    for (int k = 0; k < 3; k++) val(s.S[sd].emb[k], t, q, ht, hq, f[k]);
    c = T::var(q, hq, 1);
    T w = 1.0 - c, m = f[2][0];
    Z = 1.0 + w * m - 2.0 * (c * m) + 2.0 * ((c * w) * f[2][2]);
    Y = 1.0 - 2.0 * (c * m) - (c * w) * (m * m);
  }
  T D(const T &ft, const T &fc) const { return Z * ft - 2.0 * ((c * (1.0 - c)) * (f[2][1] * fc)); }
};
