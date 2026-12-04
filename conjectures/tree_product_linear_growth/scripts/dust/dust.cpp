// Growth constant of the "dust" graphs G(n, M, delta, s0).
// Build: g++ -O2 -fopenmp -o dust dust.cpp
// Usage: ./dust n M D s0 [mode] [nsample] [seed]
//   delta = 1/D (D integer; D = M gives delta = 1/M, D = 4M gives 1/(4M), ...)
//   gap(i) = max(1, round(2^{v2(i)} * s_k / D))  (round half up)
//   mode: "exact" = BFS from all vertices; "sample" = BFS from special vertices
//         (atom ends +-2, rung midpoints, rung vertices adjacent to ends) plus
//         nsample random others; "check" = exact + sanity check (b).
#include <bits/stdc++.h>
#ifdef _OPENMP
#include <omp.h>
#endif
using namespace std;
typedef long long ll;

int n, M, N; ll D, s0;
vector<ll> s;            // s[k] = length of gen-k atom
struct Atom { ll a, b; int gen; int rungStart; }; // rung internal vertices rungStart..rungStart+(b-a-2)
vector<Atom> atoms;

ll gapf(int i, ll sk) {
  int v = __builtin_ctz(i);
  ll num = (1LL << v) * sk;           // gap = round(num / D)
  ll g = (2 * num + D) / (2 * D);
  return max(1LL, g);
}
ll build(int k, ll start) {           // returns end position
  if (k == 0) { atoms.push_back({start, start + s0, 0, -1}); return start + s0; }
  ll sk = s[k - 1], pos = start + sk;
  for (int i = 1; i <= N; i++) {
    ll e = build(k - 1, pos);
    pos = e;
    if (i < N) pos += gapf(i, sk);
  }
  pos += sk;
  atoms.push_back({start, pos, k, -1});
  return pos;
}

int main(int argc, char** argv) {
  if (argc < 5) { fprintf(stderr, "usage\n"); return 1; }
  n = atoi(argv[1]); M = atoi(argv[2]); D = atoll(argv[3]); s0 = atoll(argv[4]);
  string mode = argc > 5 ? argv[5] : "exact";
  int nsample = argc > 6 ? atoi(argv[6]) : 20000;
  unsigned seed = argc > 7 ? atoi(argv[7]) : 1;
  N = 1 << M;
  s.assign(n + 1, 0); s[0] = s0;
  for (int k = 0; k < n; k++) {
    ll t = 2 * s[k] + N * s[k];
    for (int i = 1; i < N; i++) t += gapf(i, s[k]);
    s[k + 1] = t;
  }
  ll L = build(n, 0);
  if (L != s[n]) { fprintf(stderr, "length mismatch\n"); return 1; }
  // vertices: base 0..L, then rung internals
  ll V = L + 1;
  ll predicted = L + 1;
  for (auto& at : atoms) { at.rungStart = (int)V; V += at.b - at.a - 1; predicted += at.b - at.a - 1; }
  if (V > 200000000LL) { fprintf(stderr, "too big %lld\n", V); return 1; }
  vector<vector<int>> adj(V);
  auto addE = [&](ll u, ll v) { adj[u].push_back((int)v); adj[v].push_back((int)u); };
  for (ll i = 0; i < L; i++) addE(i, i + 1);
  for (auto& at : atoms) {
    ll len = at.b - at.a; ll prev = at.a;
    for (ll j = 0; j < len - 1; j++) { addE(prev, at.rungStart + j); prev = at.rungStart + j; }
    addE(prev, at.b);
  }
  // CSR
  vector<int> off(V + 1, 0), nb;
  int maxdeg = 0;
  for (ll v = 0; v < V; v++) { off[v + 1] = off[v] + adj[v].size(); maxdeg = max(maxdeg, (int)adj[v].size()); }
  nb.reserve(off[V]);
  for (ll v = 0; v < V; v++) for (int u : adj[v]) nb.push_back(u);
  adj.clear(); adj.shrink_to_fit();
  // owner info for rung vertices
  vector<int> rungOwner(V - (L + 1));
  for (int ai = 0; ai < (int)atoms.size(); ai++) {
    auto& at = atoms[ai];
    for (ll j = 0; j < at.b - at.a - 1; j++) rungOwner[at.rungStart - (L + 1) + j] = ai;
  }
  printf("n=%d M=%d N=%d D=%lld s0=%lld  s=", n, M, N, D, s0);
  for (ll x : s) printf("%lld ", x);
  printf("\n|V|=%lld predicted=%lld %s  atoms=%zu  maxdeg=%d\n", V, predicted, V == predicted ? "OK" : "MISMATCH", atoms.size(), maxdeg);

  // sources
  vector<int> src;
  if (mode == "sample") {
    vector<char> mark(V, 0);
    for (auto& at : atoms) {
      for (ll d = -2; d <= 2; d++) { ll p = at.a + d; if (p >= 0 && p <= L) mark[p] = 1; p = at.b + d; if (p >= 0 && p <= L) mark[p] = 1; }
      ll len = at.b - at.a;
      if (len - 1 >= 1) {
        mark[at.rungStart] = 1; mark[at.rungStart + len - 2] = 1;
        mark[at.rungStart + (len - 2) / 2] = 1; mark[at.rungStart + (len - 1) / 2] = 1;
      }
    }
    mt19937_64 rng(seed);
    int added = 0, tries = 0;
    while (added < nsample && tries < 50 * nsample) { tries++; ll v = rng() % V; if (!mark[v]) { mark[v] = 2; added++; } }
    for (ll v = 0; v < V; v++) if (mark[v]) src.push_back((int)v);
    printf("sources: %zu (special %zu, random %d)\n", src.size(), src.size() - added, added);
  } else {
    for (ll v = 0; v < V; v++) src.push_back((int)v);
    printf("sources: all %lld\n", V);
  }

  int nth = 1;
#ifdef _OPENMP
  nth = omp_get_max_threads();
#endif
  // per thread: F[r] best ball size, Fsrc[r]
  vector<vector<ll>> Fth(nth), Fsrcth(nth);
  vector<ll> checkFail(nth, 0);
  #pragma omp parallel
  {
    int t = 0;
#ifdef _OPENMP
    t = omp_get_thread_num();
#endif
    vector<int> dist(V, -1), q(V);
    vector<ll> cnt;
    auto& F = Fth[t]; auto& Fs = Fsrcth[t];
    #pragma omp for schedule(dynamic, 16)
    for (size_t si = 0; si < src.size(); si++) {
      int s0v = src[si];
      int qh = 0, qt = 0; q[qt++] = s0v; dist[s0v] = 0;
      cnt.assign(1, 0);
      while (qh < qt) {
        int u = q[qh++]; int du = dist[u];
        if ((int)cnt.size() <= du) cnt.resize(du + 1, 0);
        cnt[du]++;
        for (int e = off[u]; e < off[u + 1]; e++) { int w = nb[e]; if (dist[w] < 0) { dist[w] = du + 1; q[qt++] = w; } }
      }
      ll acc = 0;
      if (F.size() < cnt.size()) { F.resize(cnt.size(), 0); Fs.resize(cnt.size(), -1); }
      for (size_t r = 0; r < cnt.size(); r++) { acc += cnt[r]; if (acc > F[r]) { F[r] = acc; Fs[r] = s0v; } }
      if (mode == "check" && s0v <= L) {
        // sanity (b): for atoms starting at s0v, dist to b equals b-a
        for (auto& at : atoms) if (at.a == s0v && dist[at.b] != at.b - at.a) checkFail[t]++;
      }
      for (int i = 0; i < qt; i++) dist[q[i]] = -1;
    }
  }
  // merge; F must be extended: ball at r beyond ecc = V
  size_t R = 0; for (auto& F : Fth) R = max(R, F.size());
  vector<ll> F(R, 0), Fs(R, -1);
  for (int t = 0; t < nth; t++) for (size_t r = 0; r < Fth[t].size(); r++) if (Fth[t][r] > F[r]) { F[r] = Fth[t][r]; Fs[r] = Fsrcth[t][r]; }
  for (size_t r = 1; r < R; r++) if (F[r] < F[r - 1]) { F[r] = F[r - 1]; Fs[r] = Fs[r - 1]; } // monotone (only matters for sources with small ecc)
  if (mode == "check") { ll cf = 0; for (ll x : checkFail) cf += x; printf("check(b): atom-end distance failures = %lld\n", cf); }

  auto describe = [&](ll v) {
    char buf[256];
    if (v <= L) {
      ll bestd = LLONG_MAX; int bg = -1; const char* side = "";
      for (auto& at : atoms) {
        ll d1 = llabs(v - at.a), d2 = llabs(v - at.b);
        if (d1 < bestd || (d1 == bestd && at.gen > bg)) { bestd = d1; bg = at.gen; side = "left"; }
        if (d2 < bestd || (d2 == bestd && at.gen > bg)) { bestd = d2; bg = at.gen; side = "right"; }
      }
      snprintf(buf, sizeof buf, "base pos %lld, %lld from %s end of gen-%d atom", v, bestd, side, bg);
    } else {
      auto& at = atoms[rungOwner[v - (L + 1)]];
      ll j = v - at.rungStart + 1; ll len = at.b - at.a;
      snprintf(buf, sizeof buf, "rung of gen-%d atom (len %lld), %lld from left end / %lld from right", at.gen, len, j, len - j);
    }
    return string(buf);
  };
  double c = 0, cp = 0; size_t rc = 1, rcp = 1;
  for (size_t r = 1; r < R; r++) {
    double x = (double)F[r] / r, y = (double)(F[r] - 1) / r;
    if (x > c) { c = x; rc = r; }
    if (y > cp) { cp = y; rcp = r; }
  }
  printf("RESULT c=%.4f r=%zu f=%lld v=[%s]\n", c, rc, F[rc], describe(Fs[rc]).c_str());
  printf("RESULT c'=%.4f r=%zu f=%lld v=[%s]\n", cp, rcp, F[rcp], describe(Fs[rcp]).c_str());
  // profile: top local values of F(r)/r at a few r
  printf("profile (r: f/r):");
  for (size_t r = 1; r < R; r = (r < 8 ? r + 1 : r * 3 / 2)) printf(" %zu:%.2f", r, (double)F[r] / r);
  printf("\n");
  return 0;
}
