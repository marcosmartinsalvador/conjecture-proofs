/* Independent rotation-system checker, implementation 2 (C).
 * Written from a specification only; shares no code with check_py.py or with the generator.
 * Method: darts are integer ids (off[v]+i = dart v -> rot[v][i]); face permutation built as an
 * int array; "after" faces counted by a visited-array cycle walk, "before" faces by union-find.
 *
 * Usage: check_c FILE tri L M N
 *        check_c FILE bip A B [u-v ...]
 * Output (one line): OK|FAIL V E F F_before chi genus g_expected | hist len:count ... | errors
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXV 2000
static int *rot[MAXV];
static int deg[MAXV];
static int nv = 0;

static char errbuf[4096];
static int ok = 1;
static void fail(const char *s) {
    ok = 0;
    if (strlen(errbuf) + strlen(s) + 3 < sizeof errbuf) { strcat(errbuf, s); strcat(errbuf, "; "); }
}

/* minimal parser for a JSON list of lists of non-negative ints */
static void parse(FILE *f) {
    int c, depth = 0, cap = 0, cur = -1, innum = 0;
    long val = 0;
    int *buf = NULL; int len = 0;
    while ((c = fgetc(f)) != EOF) {
        if (c >= '0' && c <= '9') { val = innum ? val * 10 + (c - '0') : (c - '0'); innum = 1; continue; }
        if (innum) {
            if (depth != 2) { fprintf(stderr, "number at depth %d\n", depth); exit(2); }
            if (len == cap) { cap = cap ? 2 * cap : 16; buf = realloc(buf, cap * sizeof(int)); }
            buf[len++] = (int)val; innum = 0;
        }
        if (c == '[') {
            depth++;
            if (depth == 2) { len = 0; cap = 0; buf = NULL; cur = nv; }
            if (depth > 2) { fprintf(stderr, "too deep\n"); exit(2); }
        } else if (c == ']') {
            if (depth == 2) {
                if (nv >= MAXV) { fprintf(stderr, "too many vertices\n"); exit(2); }
                rot[cur] = buf; deg[cur] = len; nv++;
            }
            depth--;
        } else if (c == ',' || c == ' ' || c == '\n' || c == '\r' || c == '\t') {
        } else { fprintf(stderr, "unexpected char %c\n", c); exit(2); }
    }
}

static int *ufp;
static int find(int x) { while (ufp[x] != x) { ufp[x] = ufp[ufp[x]]; x = ufp[x]; } return x; }

int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage\n"); return 2; }
    FILE *f = fopen(argv[1], "r");
    if (!f) { perror("open"); return 2; }
    parse(f); fclose(f);

    int V, tri = strcmp(argv[2], "tri") == 0;
    long l = 0, m = 0, n = 0, A = 0, B = 0;
    /* expected adjacency matrix */
    static unsigned char want[MAXV][MAXV];
    if (tri) {
        l = atol(argv[3]); m = atol(argv[4]); n = atol(argv[5]);
        V = (int)(l + m + n);
        for (int v = 0; v < V; v++) for (int u = 0; u < V; u++) {
            int pv = v < m ? 0 : (v < m + n ? 1 : 2);
            int pu = u < m ? 0 : (u < m + n ? 1 : 2);
            want[v][u] = pv != pu;
        }
    } else {
        A = atol(argv[3]); B = atol(argv[4]);
        V = (int)(A + B);
        for (int v = 0; v < V; v++) for (int u = 0; u < V; u++)
            want[v][u] = (v < A) != (u < A);
        for (int k = 5; k < argc; k++) {
            int x, y;
            if (sscanf(argv[k], "%d-%d", &x, &y) != 2) { fprintf(stderr, "bad edge\n"); return 2; }
            if (want[x][y] || x == y) { fprintf(stderr, "extra edge duplicates\n"); return 2; }
            want[x][y] = want[y][x] = 1;
        }
    }
    if (nv != V) { printf("FAIL vertex count %d != %d\n", nv, V); return 1; }

    /* check 1: each rot[v] lists exactly the wanted neighbours, once each */
    static int pos[MAXV][MAXV];
    for (int v = 0; v < V; v++) for (int u = 0; u < V; u++) pos[v][u] = -1;
    long twoE = 0;
    for (int v = 0; v < V; v++) {
        int cnt = 0;
        for (int u = 0; u < V; u++) cnt += want[v][u];
        if (cnt != deg[v]) fail("degree mismatch");
        for (int i = 0; i < deg[v]; i++) {
            int u = rot[v][i];
            if (u < 0 || u >= V) { fail("out of range"); continue; }
            if (!want[v][u]) fail("non-edge listed");
            if (pos[v][u] != -1) fail("repeat");
            pos[v][u] = i;
        }
        twoE += deg[v];
    }
    if (!ok) { printf("FAIL %s\n", errbuf); return 1; }
    long E = twoE / 2;
    if (tri && E != l * (m + n) + m * n) fail("E != l(m+n)+mn");

    int *off = malloc((V + 1) * sizeof(int));
    off[0] = 0;
    for (int v = 0; v < V; v++) off[v + 1] = off[v] + deg[v];
    int D = off[V];
    int *succ = malloc(D * sizeof(int)), *pred_succ = malloc(D * sizeof(int));
    for (int v = 0; v < V; v++) for (int i = 0; i < deg[v]; i++) {
        int u = rot[v][i];
        int j = pos[u][v];
        succ[off[v] + i] = off[u] + (j + 1) % deg[u];
        pred_succ[off[v] + i] = off[u] + (j - 1 + deg[u]) % deg[u];
    }
    /* permutation check */
    int *hit = calloc(D, sizeof(int)), *hit2 = calloc(D, sizeof(int));
    for (int d = 0; d < D; d++) { hit[succ[d]]++; hit2[pred_succ[d]]++; }
    for (int d = 0; d < D; d++) if (hit[d] != 1 || hit2[d] != 1) { fail("not a permutation"); break; }

    /* "after": cycle walk */
    char *vis = calloc(D, 1);
    long *hist = calloc(D + 1, sizeof(long));
    long F = 0;
    for (int d = 0; d < D; d++) if (!vis[d]) {
        int L = 0, x = d;
        while (!vis[x]) { vis[x] = 1; x = succ[x]; L++; }
        hist[L]++; F++;
    }
    /* "before": union-find component count */
    ufp = malloc(D * sizeof(int));
    for (int d = 0; d < D; d++) ufp[d] = d;
    for (int d = 0; d < D; d++) { int a = find(d), b = find(pred_succ[d]); if (a != b) ufp[a] = b; }
    long Fb = 0;
    for (int d = 0; d < D; d++) if (find(d) == d) Fb++;
    if (F != Fb) fail("after/before face counts differ");

    long chi = V - E + F;
    long gexp = -999;
    if (tri) {
        long x = (l - 2) * (m + n - 2);
        gexp = x >= 0 ? (x + 3) / 4 : x / 4; /* C truncates toward zero = ceil for x<0 */
        if (chi != 2 - 2 * gexp) fail("Euler char != 2-2g");
    }
    if (chi % 2) fail("odd chi");
    printf("%s %d %ld %ld %ld %ld %ld %ld |", ok ? "OK" : "FAIL", V, E, F, Fb, chi, (2 - chi) / 2, gexp);
    for (int k = 1; k <= D; k++) if (hist[k]) printf(" %d:%ld", k, hist[k]);
    printf(" | %s\n", errbuf);
    return ok ? 0 : 1;
}
