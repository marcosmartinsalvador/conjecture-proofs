// place.cpp -- Part 2: place the squares 1/n, N0 <= n < M, in the free boxes left by
// Part 1 (replay.py), and write the account of what is left at the end.
//
// Lengths are fixed-point integers in units of 2^-112 held in unsigned __int128.
// Every length is an interval [lo, hi] that is proved to contain the true value;
// rounding always goes outward.  A square is only placed after an exact integer
// comparison shows that it fits.  Floating point is used only to *choose*
// (targets, schedules); never to decide that something fits or to bound the account.
//
// Steps:
//   1. read the Part 1 boxes; the largest is the reservoir, long thin ones are cut;
//   2. every other free box gets a target label (its "due"), chosen among random
//      candidates by a histogram of planned widths by height, and waits in a heap;
//   3. labels n = N0, N0+1, ... in order: a due box takes consecutive labels as a row
//      (move 1); labels no box needs are collected and put in staggered grids cut
//      from the reservoir (move 2);
//   4. a box that cannot take a label before M is counted in the account at once
//      (never stored): initial row (bin, R, S) or end piece (R, S);
//   5. at M: the last labels, the boxes still waiting, the account file.
//
// Usage: place <part1_boxes.txt> <account.txt> [key=value ...]
//   keys: logM (33), J (45000), seed, and the tuning parameters listed in Params.
//   The defaults are the parameters of the full run reported in README.md.
#include <algorithm>
#include <chrono>
#include <cinttypes>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <queue>
#include <string>
#include <vector>

typedef unsigned __int128 u128;
typedef uint64_t u64;
typedef uint32_t u32;

static const int FB = 112;                 // fractional bits
static const double UNIT = 0x1p-112;       // value of one unit
static const u128 ONE = (u128)1 << FB;

static void die(const char* msg) { fprintf(stderr, "FATAL: %s\n", msg); exit(2); }
#define CHECK(c, msg) do { if (!(c)) die(msg); } while (0)

// ---------------------------------------------------------------- intervals
struct Iv { u128 lo, hi; };
// u128 -> double without the slow library conversion (relative error ~1e-16; used only to choose)
static inline double dbl(u128 x) {
    return ((double)(u64)(x >> 64) * 0x1p64 + (double)(u64)x) * UNIT;
}

// floor(2^112 / n) by two hardware divisions (n < 2^48).  1/n lies in [q, q+1].
static inline Iv inv(u64 n) {
    u64 hi = (1ULL << 48) / n, r = (1ULL << 48) % n, lo, rem;
    __asm__("divq %4" : "=a"(lo), "=d"(rem) : "a"(0ULL), "d"(r), "r"(n));
    u128 q = ((u128)hi << 64) | lo;
    return {q, q + 1};
}

static std::string u128s(u128 x) {
    if (x == 0) return "0";
    char b[64]; int i = 63; b[i] = 0;
    while (x) { b[--i] = '0' + (int)(x % 10); x /= 10; }
    return std::string(b + i);
}
static u128 parse_u128(const char* s) {
    u128 x = 0;
    for (; *s >= '0' && *s <= '9'; s++) {
        CHECK(x <= (~(u128)0 - 9) / 10, "number too large");
        x = x * 10 + (*s - '0');
    }
    return x;
}

// ---------------------------------------------------------------- parameters
struct Params {
    int logM = 33;
    u64 J = 45000;
    u64 seed = 12345;
    double gT = 1.03;       // target relative gap for a box of height T, in units of 60.4/J ...
    double alpha = 0.0;     // ... times (H/(H1 T))^alpha for H > H1 T
    double H1 = 700;        // (in units of T)
    double beta = 0.0;      // ... and times (T/H)^beta for T < H < H1 T
    double gmax = 0.05;     // cap on the target relative gap
    double spread = 0.5;    // targets spread over [g, (1+spread) g]
    int cand = 8;           // random candidates per target
    int rmax = 32;          // rows of a staggered grid
    double rkappa = 0.125;  // grid rows <= rkappa * n / columns (keeps label span small)
    double thin = 1000;     // Part 1 boxes longer than thin*height are cut
    int thinparts = 64;
    double topg = 1.0;      // top slack of a grid = topg * target gap
    int endgame = 1;        // serve boxes just above T before M with smaller gaps
    double band = 1.15;     // penalized heights (T, T(1 + band*60.4/J)); 0: off
    double endmin = 1.04;   // end game: smallest new gap, in units of 60.4 T/J
    int verbose = 1;
    double stop = 0;        // diagnostics: stop the main loop at this label (0: run to M)
};
static Params P;

// ---------------------------------------------------------------- global state
static u64 M, N0, cur;          // labels N0 .. M-1; cur = next label to use
static u128 Tu;                 // T = 1/M in units
static double Treal;
static std::vector<u128> F;     // F[j - J] = floor(b(j) in units), J <= j <= jmax + 21
static u64 jmax;
static u128 cutoff;             // floor(60.4 T / J in units)

static inline u128 Fb(u64 j) { return F[j - P.J]; }

// random numbers (splitmix64)
static u64 rs;
static inline u64 rnd() {
    u64 z = (rs += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}
static inline double urand() { return (rnd() >> 11) * 0x1p-53; }

// ---------------------------------------------------------------- the account
static std::vector<u128> Wbin;  // sum of upper bounds of widths of initial rows, per bin
static u128 Racc = 0, Sacc = 0; // upper bounds of R and S
static u128 Rpart[4], Spart[4]; // by kind: 0 initial rows, 1 small end pieces, 2 strips, 3 unused
// free area of the counted boxes (only a check): Kahan-compensated sum
static double area_sum = 0, area_c = 0;
static inline void area_add(double x) {
    double y = x - area_c, t = area_sum + y;
    area_c = (t - area_sum) - y; area_sum = t;
}
static u64 n_init_rows = 0, n_end_pieces = 0, n_strips = 0;

// Find the bin j of a height h (h.hi <= T, h.lo > cutoff), or -1 if h is not
// provably inside one bin.  hint: a nearby bin (updated).
static inline long bin_guess(const Iv& h) {
    long j = (long)(P.J * std::cbrt(Treal / dbl(h.hi)));
    return std::max((long)P.J, std::min((long)jmax, j));
}
static inline long bin_of(const Iv& h, long& hint) {
    long j = hint;
    // a good hint (the previous gap of the same row) is used as it is; otherwise a guess
    if (j < (long)P.J || j > (long)jmax || (j - 8 >= (long)P.J && Fb(j - 8) < h.hi) ||
        (j + 8 <= (long)jmax && Fb(j + 8) >= h.hi))
        j = bin_guess(h);
    while (j > (long)P.J && Fb(j) < h.hi) j--;
    while (j < (long)jmax && Fb(j + 1) >= h.hi) j++;
    hint = j;
    // now F[j] >= h.hi, and F[j+1] < h.hi or j == jmax
    if (Fb(j) >= h.hi && Fb(j + 1) < h.lo) return j;
    return -1;
}

// A free box that stays free until the end: count it.  w, h: its sides (any order).
static long acc_hint = -1;
static void account(Iv a, Iv b, long* hint = &acc_hint) {
    if (a.hi > b.hi) std::swap(a, b);   // a: the side with the smaller upper bound
    if (a.hi == 0) return;              // a side exactly zero: no box
    area_add(dbl(a.lo) * dbl(b.lo));
    // shorter side H in [min lo, min hi] = [min(a.lo,b.lo), a.hi]; longer W in [max lo, b.hi]
    Iv H = {std::min(a.lo, b.lo), a.hi}, W = {std::max(a.lo, b.lo), b.hi};
    if (H.hi <= Tu && H.lo > cutoff) {
        long j = bin_of(H, *hint);
        if (j >= 0) {
            // an initial row in bin j
            Wbin[j - P.J] += W.hi;
            u64 k = 1;
            double kd = dbl(W.lo) / dbl(H.hi);
            if (kd > 1) k = (u64)kd;
            while (k > 1 && (u128)k * H.hi > W.lo) k--;
            while ((u128)(k + 1) * H.hi <= W.lo) k++;
            // k <= W/H and b(j+20) < H, so k*F[j+20] <= W.lo
            u128 e = W.hi - (u128)k * Fb(j + 20);
            u128 mx = std::max(H.hi, e), mn = std::min(H.hi, e);
            Racc += mx; Sacc += mn; Rpart[0] += mx; Spart[0] += mn;
            CHECK(((Racc | Sacc | Wbin[j - P.J]) >> 120) == 0, "account overflow");
            n_init_rows++;
            return;
        }
    }
    // an end piece: cut into k strips of width <= T across the side a
    u128 k = 1;
    if (a.hi > Tu) k = (a.hi + Tu - 1) / Tu;
    int part = (k > 1) ? 2 : 1;
    CHECK(b.hi <= ((u128)1 << 120) / k, "account overflow");
    Racc += k * b.hi; Sacc += a.hi; Rpart[part] += k * b.hi; Spart[part] += a.hi;
    CHECK(((Racc | Sacc) >> 120) == 0, "account overflow");
    if (k > 1) n_strips++; else n_end_pieces++;
}

// ---------------------------------------------------------------- histogram of widths by height
// Cells evenly spaced in ln(height), CPL cells per unit of ln.  Used only to choose targets.
static const double CPL = 250.0, LOFF = 90.0;
static std::vector<double> hist;
static inline long cell(double h) {
    long c = (long)((std::log(h) + LOFF) * CPL);
    if (c < 0) c = 0;
    if (c >= (long)hist.size()) c = hist.size() - 1;
    return c;
}
// add width w spread evenly in h over [h0, h1] (real lengths)
static void hist_add(double h0, double h1, double w) {
    if (!(h0 > 0)) h0 = 1e-38;
    if (h1 < h0) h1 = h0;
    long c0 = cell(h0), c1 = cell(h1);
    if (c0 == c1) { hist[c0] += w; return; }
    double span = h1 - h0;
    for (long c = c0; c <= c1; c++) {
        double a = (c == c0) ? h0 : std::exp((double)c / CPL - LOFF);
        double b = (c == c1) ? h1 : std::exp((double)(c + 1) / CPL - LOFF);
        hist[c] += w * (b - a) / span;
    }
}
// Heights in (T, band_hi) can neither take a label before M with a gap above 60.4T/J nor be an
// initial row: such a box ends as strips.  Targets whose gaps would fall there are penalized.
static double band_lo = 0, band_hi = 0;
static inline double band_penalty(double h0, double h1) {
    if (band_hi <= band_lo || h1 <= band_lo || h0 >= band_hi) return 0;
    if (h1 <= h0) return 1.0;
    return (std::min(h1, band_hi) - std::max(h0, band_lo)) / (h1 - h0);
}
static double hist_score(double h0, double h1) {
    if (!(h0 > 0)) h0 = 1e-38;
    if (h1 < h0) h1 = h0;
    double pen = band_penalty(h0, h1);
    long c0 = cell(h0), c1 = cell(h1);
    if (c0 == c1) return hist[c0] + pen;
    double span = h1 - h0, s = 0;
    for (long c = c0; c <= c1; c++) {
        double a = (c == c0) ? h0 : std::exp((double)c / CPL - LOFF);
        double b = (c == c1) ? h1 : std::exp((double)(c + 1) / CPL - LOFF);
        s += hist[c] * (b - a) / span;
    }
    return s + pen;
}
// predicted gaps of a box of height H, width W served as a row from label n0
static inline void pred_range(double H, double W, u64 n0, double& h0, double& h1) {
    h0 = H - 1.0 / (double)n0;
    h1 = H - std::exp(-W) / (double)n0;
}

// ---------------------------------------------------------------- waiting boxes
struct QBox {
    u64 due;                 // first label it takes
    u64 hl[2], wl[2];        // lower ends of height (shorter side) and width
    u32 dh, dw;              // hi - lo
    u32 kind, pad;
};
static inline u128 get(const u64* p) { return ((u128)p[1] << 64) | p[0]; }
static inline void put(u64* p, u128 x) { p[0] = (u64)x; p[1] = (u64)(x >> 64); }
struct QCmp { bool operator()(const QBox& a, const QBox& b) const { return a.due > b.due; } };
struct PQ : std::priority_queue<QBox, std::vector<QBox>, QCmp> { const std::vector<QBox>& raw() const { return c; } };
static PQ heap;
static size_t heap_peak = 0;

enum { K_P1 = 0, K_GAP, K_END, K_TOP, K_LEFT, K_INNER, K_STRIP, NKIND };
static u64 made[NKIND], stored[NKIND];
static double wstored[NKIND];   // widths of the boxes scheduled, by kind (diagnostics)

static double c0;   // 60.4 / J
static double g_base(double H) {
    double x = H / Treal, g = P.gT * c0;
    if (x > P.H1) g *= std::pow(P.H1, -P.beta) * std::pow(x / P.H1, P.alpha);
    else if (x > 1) g *= std::pow(x, -P.beta);
    return std::min(g, P.gmax);
}

// A new free box with sides a, b.  Either schedule it (it will take labels before M)
// or count it in the account.
static void make_box(Iv a, Iv b, int kind) {
    made[kind]++;
    if (a.hi > b.hi || (a.hi == b.hi && a.lo > b.lo)) std::swap(a, b);
    if (a.hi == 0) return;
    Iv H = a, W = b;                    // H: the shorter side (as far as known)
    double Hr = dbl(H.lo), Wr = dbl(W.lo);
    // can it hold any label n < M at all?
    if (H.lo < inv(M - 1).hi || Wr * (double)M < 1.0) { account(H, W); hist_add(Hr, Hr, Wr); return; }
    // choose a target among random candidates: the one whose gaps fall in the emptiest cells
    double gb = g_base(Hr);
    u64 best_due = 0; double best_score = 1e300;
    for (int t = 0; t < P.cand; t++) {
        double g = gb * (1.0 + P.spread * urand());
        double nd = std::ceil(1.0 / (Hr * (1.0 - g)));
        if (P.endgame && nd >= (double)M && Hr > Treal * (1.0 + P.endmin * c0 * 1.02)) {
            // just above T: take the smallest gap that still keeps the new gaps above 60.4T/J
            double gmin = P.endmin * c0 * Treal / Hr;
            nd = std::ceil(1.0 / (Hr * (1.0 - gmin * (1.0 + 0.3 * urand()))));
        }
        if (nd >= (double)M) continue;
        u64 due = (u64)nd;
        if (due < cur) due = cur;
        double h0, h1; pred_range(Hr, Wr, due, h0, h1);
        double sc = hist_score(h0, h1);
        if (sc < best_score) { best_score = sc; best_due = due; }
    }
    if (best_due == 0) { account(H, W); hist_add(Hr, Hr, Wr); return; }
    CHECK(H.hi - H.lo < (1ULL << 32) && W.hi - W.lo < (1ULL << 32), "interval too wide");
    QBox q;
    q.due = best_due; put(q.hl, H.lo); put(q.wl, W.lo);
    q.dh = (u32)(H.hi - H.lo); q.dw = (u32)(W.hi - W.lo); q.kind = kind; q.pad = 0;
    double h0, h1; pred_range(Hr, Wr, best_due, h0, h1);
    hist_add(h0, h1, Wr);       // its future gaps
    hist_add(Hr, Hr, Wr);       // itself, while it waits
    heap.push(q);
    stored[kind]++; wstored[kind] += Wr;
    if (heap.size() > heap_peak) heap_peak = heap.size();
}

// ---------------------------------------------------------------- move 1: a row
static u64 n_rows = 0, labels_rows = 0, labels_grid = 0;
static u64 n_squares = 0;       // squares placed in Part 2 (must be M - N0 at the end)
static void serve(const QBox& q) {
    Iv H = {get(q.hl), get(q.hl) + q.dh}, W = {get(q.wl), get(q.wl) + q.dw};
    double Hr = dbl(H.lo), Wr = dbl(W.lo);
    double p0, p1; pred_range(Hr, Wr, q.due, p0, p1);
    hist_add(p0, p1, -Wr);      // no longer a prediction
    hist_add(Hr, Hr, -Wr);      // no longer waiting
    Iv s = inv(cur);
    if (s.hi > H.lo || s.hi > W.lo) {   // the label does not fit yet (rounding in the schedule)
        QBox r = q; r.due = cur + 1;
        if (r.due >= M) { account(H, W); hist_add(Hr, Hr, Wr); return; }
        pred_range(Hr, Wr, r.due, p0, p1);
        hist_add(p0, p1, Wr); hist_add(Hr, Hr, Wr);
        heap.push(r);
        return;
    }
    u128 sl = 0, sh = 0;          // sum of the squares' sides
    long hint = -1;
    double fw = 0, fh0 = 0, fh1 = 0;  // final gaps of this row: width and height range
    u64 n0 = cur;
    while (cur < M) {
        s = inv(cur);
        if (sh + s.hi > W.lo) break;          // the next square does not fit in the width
        sl += s.lo; sh += s.hi; n_squares++;
        Iv gap = {H.lo - s.hi, H.hi - s.lo};  // the box above the square: s x gap
        if (gap.hi <= Tu) {                   // it stays free until the end
            account(gap, s, &hint);
            double gr = dbl(gap.lo);
            if (fw == 0) fh0 = gr;
            fh1 = gr; fw += dbl(s.lo);
        } else {
            make_box(s, gap, K_GAP);
        }
        cur++;
    }
    if (fw > 0) hist_add(fh0, fh1, fw);
    labels_rows += cur - n0;
    n_rows++;
    // the box at the end of the row: H x (W - sum)
    CHECK(W.lo >= sh, "row overflow");
    make_box(H, Iv{W.lo - sh, W.hi - sl}, K_END);
}

// ---------------------------------------------------------------- the reservoir and move 2
static Iv rx, ry;   // reservoir sides, rx the shorter one (strips are cut across it)
static void res_orient() { if (ry.lo < rx.lo) std::swap(rx, ry); }
static u64 n_grids = 0, n_striprows = 0;

// Cut a strip rx x Y (Y exact) off the reservoir.
static double cut_area = 0, grid_sq_area = 0;
static void cut_strip(u128 Y) {
    CHECK(ry.lo >= Y, "strip does not fit in the reservoir");
    cut_area += dbl(rx.lo) * dbl(Y);
    ry.lo -= Y; ry.hi -= Y;
    res_orient();
}

// A strip row: squares labels[0..k) side by side in a strip rx x s(first) cut from the reservoir.
static void strip_row(const u64* lab, size_t k) {
    if (k == 0) return;
    Iv H = inv(lab[0]);
    u128 Y = H.hi;                       // exact strip height
    Iv X = rx;                           // strip width: the shorter side of the reservoir
    cut_strip(Y);
    u128 sl = 0, sh = 0;
    for (size_t i = 0; i < k; i++) {
        Iv s = inv(lab[i]);
        sl += s.lo; sh += s.hi; grid_sq_area += dbl(s.lo) * dbl(s.lo); n_squares++;
        CHECK(sh <= X.lo, "strip row too long");
        make_box(s, Iv{Y - s.hi, Y - s.lo}, K_STRIP);
    }
    make_box(Iv{Y, Y}, Iv{X.lo - sh, X.hi - sl}, K_STRIP);
    n_striprows++;
}

// Staggered grid: r rows, c columns, labels sorted increasingly (sizes decreasing).
// s(i,j) = 1/lab[i + j r].  Strip of width X = rx and exact height Y.
static std::vector<Iv> gS, gXprev, gXcur, gY, gSprev, gScur;
static void grid(const u64* lab, int r, size_t c) {
    size_t cnt = (size_t)r * c;
    CHECK(lab[cnt - 1] <= 2 * lab[0], "grid labels span more than a factor 2");
    gS.resize(cnt); gY.assign(c, Iv{0, 0});
    gXprev.resize(c + 1); gXcur.resize(c + 1); gSprev.resize(c + 1); gScur.resize(c + 1);
    for (size_t p = 0; p < cnt; p++) gS[p] = inv(lab[p]), grid_sq_area += dbl(gS[p].lo) * dbl(gS[p].lo);
    n_squares += cnt;
    auto S = [&](int i, size_t j) -> const Iv& { return gS[i + j * r]; };
    Iv X = rx;
    // Y(r,0) = sum of the first column; the strip height adds a slack on top
    u128 y0h = 0;
    for (int i = 0; i < r; i++) y0h += S(i, 0).hi;
    // choose the top slack: the top gaps are s(r-1,j) x (Y - Y(r,j))
    double slast = dbl(S(r - 1, c - 1).lo);
    double stag = 0;   // approximate Y(r,0) - Y(r,c-1)
    for (int i = 0; i < r; i++) stag += dbl(S(i, 0).lo) - dbl(S(i, c - 1).lo);
    double gb = g_base(slast) * P.topg;
    double best = 1e300, bestd = 0;
    for (int t = 0; t < P.cand; t++) {
        double d = gb * (1.0 + P.spread * urand()) * slast;
        double sc = hist_score(d, d + stag);
        if (sc < best) { best = sc; bestd = d; }
    }
    u128 Y = y0h + (u128)(bestd / UNIT);
    if (P.verbose >= 2) {
        double sq = 0; for (size_t p = 0; p < cnt; p++) sq += dbl(gS[p].lo) * dbl(gS[p].lo);
        fprintf(stderr, "grid r=%d c=%zu labels %" PRIu64 "..%" PRIu64 " X=%.3e Y=%.3e strip %.3e squares %.3e res %.3e x %.3e\n",
                r, c, lab[0], lab[cnt - 1], dbl(X.lo), dbl(Y), dbl(X.lo) * dbl(Y), sq, dbl(rx.lo), dbl(ry.lo));
    }
    cut_strip(Y);
    // rows of the grid, bottom to top
    for (int i = 0; i < r; i++) {
        // suffix sums: Scur[j] = sum_{v>=j} s(i,v); X(i,j) = X - Scur[j]
        gScur[c] = Iv{0, 0};
        for (size_t j = c; j-- > 0;) {
            gScur[j].lo = gScur[j + 1].lo + S(i, j).lo;
            gScur[j].hi = gScur[j + 1].hi + S(i, j).hi;
        }
        if (i == 0) CHECK(gScur[0].hi <= X.lo, "grid row 0 too long");
        // left box [0, X(i,0)] x [Y(i,0), Y(i+1,0)] (up to Y in the last row)
        CHECK(gScur[0].hi <= X.lo && gY[0].hi <= Y, "grid order");
        Iv xl = {X.lo - gScur[0].hi, X.hi - gScur[0].lo};
        Iv ht = (i < r - 1) ? S(i, 0) : Iv{Y - gY[0].hi, Y - gY[0].lo};
        make_box(xl, ht, K_LEFT);
        // inner gaps (i,j), 1 <= j < c: [X(i-1,j), X(i,j)] x [Y(i,j), Y(i,j-1)]
        if (i > 0) {
            long hint = -1;
            for (size_t j = 1; j < c; j++) {
                Iv w = {gSprev[j].lo - gScur[j].hi, gSprev[j].hi - gScur[j].lo};
                Iv h = {gY[j - 1].lo - gY[j].hi, gY[j - 1].hi - gY[j].lo};
                CHECK(gSprev[j].lo >= gScur[j].hi && gY[j - 1].lo >= gY[j].hi, "grid order");
                if (w.hi <= Tu && h.hi <= Tu) account(w, h, &hint), made[K_INNER]++;
                else make_box(w, h, K_INNER);
            }
        }
        // Y(i+1,j) = Y(i,j) + s(i,j)
        for (size_t j = 0; j < c; j++) { gY[j].lo += S(i, j).lo; gY[j].hi += S(i, j).hi; }
        std::swap(gSprev, gScur);
    }
    CHECK(gY[0].hi <= Y, "grid too tall");
    // top boxes [X(r-1,j), X(r-1,j+1)] x [Y(r,j), Y]
    for (size_t j = 0; j < c; j++) make_box(S(r - 1, j), Iv{Y - gY[j].hi, Y - gY[j].lo}, K_TOP);
    n_grids++;
}

// labels waiting for a grid
static std::vector<u64> buf;
static int g_r = 0;              // rows of the grid being collected
static u128 row0 = 0;            // sum of upper bounds of row 0 so far
static size_t g_c = 0;           // columns so far

static void start_buffer_from(std::vector<u64>& rest);
static void close_grid(bool final) {
    size_t c = buf.size() / g_r;
    std::vector<u64> rest(buf.begin() + c * g_r, buf.end());
    if (c > 0) grid(buf.data(), g_r, c);
    buf.clear();
    if (final) {
        // what is left: strip rows
        size_t i = 0;
        while (i < rest.size()) {
            Iv s0 = inv(rest[i]);
            u128 sum = 0; size_t k = 0;
            while (i + k < rest.size() && sum + inv(rest[i + k]).hi <= rx.lo) { sum += inv(rest[i + k]).hi; k++; }
            CHECK(k > 0, "strip row empty");
            (void)s0;
            strip_row(rest.data() + i, k);
            i += k;
        }
        return;
    }
    start_buffer_from(rest);
}
static void add_label(u64 n);
static void start_buffer_from(std::vector<u64>& rest) {
    g_r = 0; row0 = 0; g_c = 0;
    for (u64 n : rest) add_label(n);
}
static void add_label(u64 n) {
    if (buf.empty()) {
        // a new grid: as many columns as fit across rx; rows limited so that labels span little
        double cest = dbl(rx.lo) * (double)n;
        long r = (long)(P.rkappa * (double)n / std::max(cest, 1.0));
        g_r = (int)std::max(1L, std::min((long)P.rmax, r));
        row0 = 0; g_c = 0;
    }
    if (!buf.empty() && n > 2 * buf[0]) {
        // the labels would span more than a factor 2: close the grid now, the rest as strip rows
        close_grid(true);
        add_label(n);
        return;
    }
    if (buf.size() % g_r == 0) {
        // n would head a new column: does it still fit across?
        Iv s = inv(n);
        if (row0 + s.hi > rx.lo) {
            close_grid(false);
            add_label(n);
            return;
        }
        row0 += s.hi; g_c++;
    }
    buf.push_back(n);
}

// ---------------------------------------------------------------- input
static std::vector<std::pair<Iv, Iv>> part1;
static void read_part1(const char* path) {
    FILE* f = fopen(path, "r");
    CHECK(f, "cannot open Part 1 boxes");
    char line[1024];
    CHECK(fgets(line, sizeof line, f), "empty file");
    unsigned long long m, cnt;
    CHECK(fscanf(f, "%llu %llu", &m, &cnt) == 2, "bad header");
    N0 = m;
    char a[4][128];
    for (u64 i = 0; i < cnt; i++) {
        CHECK(fscanf(f, "%127s %127s %127s %127s", a[0], a[1], a[2], a[3]) == 4, "bad box line");
        Iv x = {parse_u128(a[0]), parse_u128(a[1])}, y = {parse_u128(a[2]), parse_u128(a[3])};
        CHECK(x.lo <= x.hi && y.lo <= y.hi, "bad interval");
        part1.push_back({x, y});
    }
    fclose(f);
}

// ---------------------------------------------------------------- main
int main(int argc, char** argv) {
    if (argc < 3) { fprintf(stderr, "usage: place part1_boxes.txt account.txt [key=value ...]\n"); return 1; }
    for (int i = 3; i < argc; i++) {
        const char* kv = argv[i]; const char* eq = strchr(kv, '=');
        CHECK(eq, "argument must be key=value");
        std::string k(kv, eq - kv); const char* v = eq + 1;
        if (k == "logM") P.logM = atoi(v);
        else if (k == "J") P.J = strtoull(v, 0, 10);
        else if (k == "seed") P.seed = strtoull(v, 0, 10);
        else if (k == "gT") P.gT = atof(v);
        else if (k == "alpha") P.alpha = atof(v);
        else if (k == "H1") P.H1 = atof(v);
        else if (k == "beta") P.beta = atof(v);
        else if (k == "gmax") P.gmax = atof(v);
        else if (k == "spread") P.spread = atof(v);
        else if (k == "cand") P.cand = atoi(v);
        else if (k == "rmax") P.rmax = atoi(v);
        else if (k == "rkappa") P.rkappa = atof(v);
        else if (k == "thin") P.thin = atof(v);
        else if (k == "thinparts") P.thinparts = atoi(v);
        else if (k == "topg") P.topg = atof(v);
        else if (k == "endgame") P.endgame = atoi(v);
        else if (k == "endmin") P.endmin = atof(v);
        else if (k == "band") P.band = atof(v);
        else if (k == "verbose") P.verbose = atoi(v);
        else if (k == "stop") P.stop = atof(v);
        else die("unknown parameter");
    }
    auto t0 = std::chrono::steady_clock::now();
    CHECK(P.logM >= 20 && P.logM <= 40, "logM out of range");
    M = 1ULL << P.logM;
    Tu = (u128)1 << (FB - P.logM);
    Treal = std::ldexp(1.0, -P.logM);
    rs = P.seed;
    c0 = 60.4 / (double)P.J;
    band_lo = Treal; band_hi = Treal * (1.0 + P.band * c0);
    hist.assign((size_t)(130 * CPL), 0.0);

    // bins: b(j) = T J^3 / j^3.  jmax: largest j with 10 J^4 > 604 j^3, i.e. b(j) > 60.4 T / J.
    u128 J3 = (u128)P.J * P.J * P.J;
    CHECK(J3 < ((u128)1 << (127 - (FB - P.logM))), "J too large");
    jmax = P.J;
    while ((u128)10 * J3 * P.J > (u128)604 * (jmax + 1) * (jmax + 1) * (jmax + 1)) jmax++;
    F.resize(jmax + 22 - P.J + 1);
    for (u64 j = P.J; j <= jmax + 22; j++) F[j - P.J] = (J3 << (FB - P.logM)) / ((u128)j * j * j);
    CHECK(F[0] == Tu, "b(J) must be T");
    cutoff = ((u128)604 * Tu) / ((u128)10 * P.J);
    CHECK(F[jmax + 1 - P.J] <= cutoff, "jmax");
    Wbin.assign(jmax - P.J + 1, 0);

    read_part1(argv[1]);
    cur = N0;
    // the reservoir: the Part 1 box of largest area
    size_t ib = 0;
    for (size_t i = 0; i < part1.size(); i++)
        if (dbl(part1[i].first.lo) * dbl(part1[i].second.lo) > dbl(part1[ib].first.lo) * dbl(part1[ib].second.lo)) ib = i;
    rx = part1[ib].first; ry = part1[ib].second; res_orient();
    long double area0 = 0;
    for (size_t i = 0; i < part1.size(); i++) {
        Iv x = part1[i].first, y = part1[i].second;
        area0 += (long double)dbl(x.lo) * dbl(y.lo);
        if (i == ib) continue;
        if (x.lo < y.lo) std::swap(x, y);       // x: the longer side
        if (dbl(x.lo) > P.thin * dbl(y.hi)) {
            // a long thin box: thinparts equal parts along x, each split in two rows
            int k = P.thinparts;
            u128 piece = x.lo / k;
            for (int p = 0; p < k; p++) {
                Iv xp = (p < k - 1) ? Iv{piece, piece} : Iv{x.lo - piece * (k - 1), x.hi - piece * (k - 1)};
                double share = 0.3 + 0.4 * ((p * 37 + 11) % k + 0.5) / k;  // different for each part
                u128 h1 = (u128)((double)y.lo * share);
                h1 = std::min(h1, y.lo);
                make_box(xp, Iv{h1, h1}, K_P1);
                make_box(xp, Iv{y.lo - h1, y.hi - h1}, K_P1);
            }
        } else {
            make_box(x, y, K_P1);
        }
    }
    if (P.verbose)
        fprintf(stderr, "start: n=%" PRIu64 " M=2^%d boxes=%zu reservoir %.4e x %.4e share %.3f\n", N0, P.logM,
                part1.size(), dbl(rx.lo), dbl(ry.lo), (double)(dbl(rx.lo) * dbl(ry.lo) / area0));

    // ------------------------------------------------ the main loop over labels
    u64 next_report = N0 * 2, last_rows = 0, last_grid = 0;
    while (cur < M) {
        if (P.stop > 0 && (double)cur >= P.stop) {
            fprintf(stderr, "stopped at %" PRIu64 "; widths scheduled by kind:", cur);
            for (int k = 0; k < NKIND; k++) fprintf(stderr, " %.3f", wstored[k]);
            fprintf(stderr, "\n");
            return 0;
        }
        if (!heap.empty() && heap.top().due <= cur) {
            QBox q = heap.top(); heap.pop();
            serve(q);
        } else {
            labels_grid++;
            add_label(cur);
            cur++;
        }
        if (cur >= next_report && P.verbose >= 3) {
            // waiting area below h, relative to h, for h = s/2^k
            double sc = 1.0 / (double)cur;
            std::vector<double> A(40, 0.0);
            std::vector<double> AK(NKIND * 4, 0.0);
            for (const QBox& q : heap.raw()) {
                double h = dbl(get(q.hl)), w = dbl(get(q.wl));
                int k = (int)std::floor(std::log2(sc / h));
                if (k < 0) k = 0;
                if (k < 40) A[k] += h * w;
                if (k >= 2 && k < 6) AK[q.kind * 4 + (k - 2)] += h * w;
            }
            fprintf(stderr, "   by kind, area/s at k=2..5:");
            for (int kk = 0; kk < NKIND; kk++) fprintf(stderr, " [%d] %.3f %.3f %.3f %.3f", kk, AK[kk*4]/sc, AK[kk*4+1]/sc, AK[kk*4+2]/sc, AK[kk*4+3]/sc);
            fprintf(stderr, "\n");
            fprintf(stderr, "   a(s/2^k):");
            double cum = 0;
            for (int k = 39; k >= 0; k--) { cum += A[k]; A[k] = cum; }
            for (int k = 0; k < 14; k++) fprintf(stderr, " %.2f", A[k] / (sc / std::ldexp(1.0, k)));
            fprintf(stderr, "\n");
        }
        if (cur >= next_report && P.verbose) {
            double share = dbl(rx.lo) * dbl(ry.lo) * (double)cur;
            double lr = labels_rows - last_rows, lg = labels_grid - last_grid;
            fprintf(stderr, "n=2^%.2f res %.3e x %.3e share %.3f rows-frac %.3f waste %.3f heap %zu rows %" PRIu64 " grids %" PRIu64 " r=%d  %.0fs\n",
                    std::log2((double)cur), dbl(rx.lo), dbl(ry.lo), share, lr / (lr + lg), cut_area / grid_sq_area - 1, heap.size(), n_rows, n_grids, g_r,
                    std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count());
            last_rows = labels_rows; last_grid = labels_grid;
            next_report = (u64)(next_report * 1.41421356);
        }
    }
    close_grid(true);
    CHECK(buf.empty() && cur == M && n_squares == M - N0, "every label must be placed exactly once");
    // everything still waiting stays free: count it
    double strip_w[NKIND] = {0}, strip_hT[8] = {0};
    while (!heap.empty()) {
        QBox q = heap.top(); heap.pop();
        double h = dbl(get(q.hl)), w = dbl(get(q.wl));
        if (h > Treal) {
            strip_w[q.kind] += w;
            int b = std::min(7, (int)((h / Treal - 1) / 0.0005));
            strip_hT[b] += w;
        }
        account(Iv{get(q.hl), get(q.hl) + q.dh}, Iv{get(q.wl), get(q.wl) + q.dw});
    }
    if (P.verbose) {
        fprintf(stderr, "waiting at the end with H > T, width by kind:");
        for (int k = 0; k < NKIND; k++) fprintf(stderr, " %.2e", strip_w[k]);
        fprintf(stderr, "\n   by (H/T-1) in steps of 0.0005:");
        for (int b = 0; b < 8; b++) fprintf(stderr, " %.2e", strip_hT[b]);
        fprintf(stderr, "\n");
    }
    CHECK(Racc < ((u128)1 << 120) && Sacc < ((u128)1 << 120), "account overflow");
    double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();

    // ------------------------------------------------ results
    long double area_res = (long double)dbl(rx.lo) * dbl(ry.lo);
    long double area_tot = (long double)area_sum + area_res;
    // quick (floating) look at condition 1
    double worst = 0; u64 worst_l = 0;
    {
        double win = 0;
        size_t nb = Wbin.size();
        std::vector<double> lw(nb);
        for (size_t i = 0; i < nb; i++) lw[i] = (double)(P.J + i) / 48.0 * dbl(Wbin[i]);
        for (size_t i = 0; i < nb; i++) {
            win += lw[i];
            if (i >= 16) win -= lw[i - 16];
            if (win > worst) { worst = win; worst_l = P.J + (i >= 15 ? i - 15 : 0); }
        }
    }
    double rxs = dbl(rx.lo) / std::sqrt(Treal), rys = dbl(ry.hi) / std::sqrt(Treal);
    fprintf(stderr, "done in %.1fs: rows %" PRIu64 " grids %" PRIu64 " striprows %" PRIu64 " heap peak %zu\n", secs, n_rows,
            n_grids, n_striprows, heap_peak);
    fprintf(stderr, "labels: rows %" PRIu64 " grids %" PRIu64 "\n", labels_rows, labels_grid);
    fprintf(stderr, "made/stored: ");
    const char* kn[NKIND] = {"p1", "gap", "end", "top", "left", "inner", "strip"};
    for (int k = 0; k < NKIND; k++) fprintf(stderr, "%s %" PRIu64 "/%" PRIu64 "  ", kn[k], made[k], stored[k]);
    fprintf(stderr, "\nwidths scheduled by kind:");
    for (int k = 0; k < NKIND; k++) fprintf(stderr, " %s %.3f", kn[k], wstored[k]);
    fprintf(stderr, "\naccount: init rows %" PRIu64 " end pieces %" PRIu64 " strips %" PRIu64 "\n", n_init_rows, n_end_pieces, n_strips);
    fprintf(stderr, "LOAD max %.4f at l=%" PRIu64 "  R %.5f (rows %.5f small %.5f strips %.5f)  S %.5f (rows %.5f small %.5f strips %.5f)\n",
            worst, worst_l, dbl(Racc), dbl(Rpart[0]), dbl(Rpart[1]), dbl(Rpart[2]), dbl(Sacc), dbl(Spart[0]),
            dbl(Spart[1]), dbl(Spart[2]));
    fprintf(stderr, "RES x0/sqrtT %.4f y0/sqrtT %.4f x0y0/T %.4f   M*area %.12Lf\n", rxs, rys,
            (double)(dbl(rx.hi) * dbl(ry.hi) / Treal), area_tot * (long double)M);

    // ------------------------------------------------ the account file
    FILE* out = fopen(argv[2], "w");
    CHECK(out, "cannot write account");
    fprintf(out, "# account of the free boxes after the squares %" PRIu64 "..M-1; lengths in units of 2^-112, upper bounds\n", N0);
    fprintf(out, "logM %d\nJ %" PRIu64 "\nfrac_bits %d\njmax %" PRIu64 "\n", P.logM, P.J, FB, jmax);
    fprintf(out, "R %s\nS %s\n", u128s(Racc).c_str(), u128s(Sacc).c_str());
    fprintf(out, "reservoir %s %s %s %s\n", u128s(rx.lo).c_str(), u128s(rx.hi).c_str(), u128s(ry.lo).c_str(), u128s(ry.hi).c_str());
    fprintf(out, "check_M_times_free_area %.12Lf\n", area_tot * (long double)M);
    fprintf(out, "counts rows %" PRIu64 " grids %" PRIu64 " initial_rows %" PRIu64 " end_pieces %" PRIu64 " strips %" PRIu64 "\n",
            n_rows, n_grids, n_init_rows, n_end_pieces, n_strips);
    size_t nz = 0;
    for (u128 w : Wbin) nz += (w != 0);
    fprintf(out, "bins %zu\n", nz);
    for (size_t i = 0; i < Wbin.size(); i++)
        if (Wbin[i]) fprintf(out, "%" PRIu64 " %s\n", P.J + i, u128s(Wbin[i]).c_str());
    fclose(out);
    return 0;
}
