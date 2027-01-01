// Test of the positivity test with inner halving (function inner of cert.cpp, which the main program uses for every box), against exact rational arithmetic in Python (innertest.py).
// stdin: "w" (0: 5x5 matrix and NI scalars in three variables, 1: 4x4 and NS scalars in two), then the coefficients and remainder of the matrix entries (i<=j) and of one scalar in hexadecimal; answer: 1 accepted or 0 refused, number of tests.
// CERTFILE: the program to be tested, "cert.cpp" or a falsified copy.
#ifndef CERTFILE
#define CERTFILE "cert.cpp"
#endif
#define main cert_main
#include CERTFILE
#undef main
template <class T> static bool rd(T &t) {
  for (int i = 0; i <= T::N; i++) {
    double x;
    if (std::scanf("%lf", &x) != 1) return false;
    (i < T::N ? t.c[i] : t.r) = x;
  }
  t.nz = true;
  return true;
}
template <int n, int K, class T> static int one() {
  Bundle<n, K, T> b;
  for (int i = 0; i < n; i++)
    for (int j = i; j < n; j++) {
      if (!rd(b.M[i][j])) return 0;
      b.M[j][i] = b.M[i][j];
    }
  T s;
  if (!rd(s)) return 0;
  b.sc[0] = s;
  for (int k = 1; k < K; k++) b.sc[k] = T(1.0);
  double c[3] = {.5, .5, .5}, h[3] = {.5, .5, .5}, lb[NS];
  for (double &x : lb) x = 1e300;
  static Stat st;
  int d;
  bad = false;
  uint64_t t0 = st.tests;
  bool ok = inner<n, K, T>(b, c, h, INNER, d, st, lb);
  std::printf("%d %d\n", int(ok), int(st.tests - t0));
  return 1;
}
template <class T> static void idx() {
  std::printf("%d", T::N);
  for (int i = 0; i < T::N; i++)
    for (int a = 0; a < T::V; a++) std::printf(" %d", T::I.e[i][a]);
  std::printf("\n");
}
int main() {
  idx<T3>();
  idx<S3>();
  int w;
  while (std::scanf("%d", &w) == 1) {
    if (!(w ? one<4, NS, S3>() : one<5, NI, T3>())) return 1;
  }
  return 0;
}
