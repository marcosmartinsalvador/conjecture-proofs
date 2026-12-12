// Direct finite experiment, independent of both table constructions.
// A failed search is inconclusive. Every success is checked separately below.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
struct Search {
    using Word = vector<int>;
    int n, k, L;
    int left;  // cycles still to be packed
    int limit; // node budget for this attempt
    int miss;  // vertices of degree 2*left outside the current path
    mt19937 rng;
    // Adjacency lists with positions for constant time removal.
    vector<vector<int>> edges, pos;
    Word part, path, rank;
    vector<array<int, 3>> count;
    array<int, 3> room{};
    vector<char> used;
    array<int, 3> quota; // edges opposite each part still available
    vector<Word> words;
    Search(int k, int a, int b, int c)
        : n(a + b + c), k(k), L(2 * k + 1), left(0), edges(n), pos(n, Word(n, -1)), part(n),
          path(L), rank(n), count(n), used(n), quota{} {
        for (int i = 0; i < n; ++i)
            part[i] = (i >= a) + (i >= a + b);
        for (int i = 0; i < n; ++i)
            rank[i] = i < a       ? (i + 1) * 1000 / a
                      : i < a + b ? (i + 1 - a) * 1000 / b
                                  : (i + 1 - a - b) * 1000 / c;
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < i; ++j)
                if (part[i] != part[j]) {
                    add(i, j);
                    add(j, i);
                    left++;
                    quota[3 - part[i] - part[j]]++;
                }
        assert(left % L == 0);
        left /= L;
    }

    // In each part, every remaining odd cycle needs a turn with neighbours
    // from two different parts. Track an upper bound on the number of such
    // turns by summing the smaller of the two remaining degrees at each vertex.
    void update(int i, int j, int h) {
        int a = part[i], b = part[j], c = 3 - a - b;
        room[a] -= min(count[i][b], count[i][c]);
        count[i][b] += h;
        room[a] += min(count[i][b], count[i][c]);
    }
    void add(int i, int j) {
        update(i, j, 1);
        assert(pos[i][j] == -1);
        pos[i][j] = edges[i].size();
        edges[i].push_back(j);
    }
    void del(int i, int j) {
        update(i, j, -1);
        int p = pos[i][j], u = edges[i].back();
        assert(p >= 0);
        edges[i][p] = u;
        pos[i][u] = p;
        edges[i].pop_back();
        pos[i][j] = -1;
    }
    void undo(int j) {
        auto &w = words[j];
        int u = w.back();
        for (int v : w) {
            add(u, v);
            add(v, u);
            quota[3 - part[u] - part[v]]++;
            u = v;
        }
        left++;
        swap(words[j], words.back());
        words.pop_back();
    }
    int deg(int v) { return (int)edges[v].size(); }
    bool full(int v) { return deg(v) == 2 * left; }
    bool possible(int depth) {
        if (depth + miss > L)
            return false;
        int need = 0;
        for (int i = 0; i < 3; i++) {
            // each crossing count in the remainder of this path has
            // prescribed parity and an upper bound
            int parity = (quota[i] - (left - 1)) & 1;
            int hi = quota[i] - (left - 1);
            if (hi < parity)
                return false;

            need += max(parity, quota[i] - (2 * k - 1) * (left - 1));
        }
        int len = L + 1 - depth;
        return need <= len;
    }

    // Try to close a single simple cycle. The edge counts and turn budgets
    // are updated temporarily, the adjacency lists only after success.
    bool dfs(int depth) {
        if (--limit < 0 || !possible(depth))
            return false;
        int u = path[depth - 1], s = path[0];
        if (depth == L) {
            if (pos[u][s] < 0)
                return false;
            update(u, s, -1);
            update(s, u, -1);
            bool ok = *min_element(room.begin(), room.end()) >= left - 1;
            update(u, s, 1);
            update(s, u, 1);
            return ok;
        }
        auto &next = edges[u];
        int d = deg(u);
        int start = rng() % d;
        if (d > 4) {
            for (int j = 0; j < 4; j++) {
                int x = rng() % d;
                if ((rank[next[x]] > rank[next[start]] || used[next[start]]) &&
                    quota[3 - part[u] - part[next[x]]] >= left && !used[next[x]])
                    start = x;
            }
        }
        for (int l = 0; l < d && limit > 0; l++) {
            int v = next[(start + l) % d];
            int i = 3 - part[u] - part[v];
            if (used[v] || quota[i] <= left - 1 || (depth + 1 == L && pos[v][s] < 0))
                continue;
            path[depth] = v;
            used[v] = 1;
            miss -= full(v);
            quota[i]--;
            update(u, v, -1);
            update(v, u, -1);
            bool ok = *min_element(room.begin(), room.end()) >= left - 1 && dfs(depth + 1);
            update(u, v, 1);
            update(v, u, 1);
            used[v] = 0;
            miss += full(v);
            quota[i]++;
            if (ok)
                return true;
        }
        return false;
    }

    // Prefer vertices of high relative index within their parts, to keep
    // a reasonably dense graph on the lower indices towards the end.
    bool step() {
        int start = rng() % n, s = start;
        miss = 0;
        for (int i = 0; i < n; i++) {
            int v = (i + start) % n;
            if (deg(v) && (!deg(s) || rank[v] > rank[s]))
                s = v;
            miss += full(v);
        }
        limit = 350;
        path[0] = s;
        used[s] = 1;
        miss -= full(s);
        bool ok = false;
        int best = -1;
        Word keep;
        int tries = left <= n * 2 ? 3 : 1;
        for (int j = 0; j < tries && limit > 0; j++) {
            if (!dfs(1))
                continue;
            int score = 0;
            for (int v : path)
                score += rank[v];
            if (score > best) {
                keep = path;
                best = score;
                ok = true;
            }
        }
        if (ok)
            path.swap(keep);
        used[s] = 0;
        if (!ok)
            return false;
        int u = path.back();
        for (int v : path) {
            del(u, v);
            del(v, u);
            quota[3 - part[u] - part[v]]--;
            u = v;
        }
        left--;
        words.push_back(path);
        return true;
    }

    // If stuck, return a few recent cycles, favouring those that touch
    // many of the remaining vertices.
    bool run(int maxfails) {
        int fails = 0;
        while (left > 0) {
            if (step())
                continue;
            if (++fails >= maxfails || words.empty())
                return false;
            int undoCount = 1 + rng() % (2 + min(fails / 200, 5));
            for (int i = 0; i < undoCount && !words.empty(); i++) {
                int j = 0, best = -1;
                for (int l = 0; l < 5; l++) {
                    int p = words.size() - 1 - rng() % min(12, int(words.size())), hits = 0;
                    for (int v : words[p])
                        hits += deg(v) > 0;
                    if (hits > best) {
                        best = hits;
                        j = p;
                    }
                }
                undo(j);
            }
        }
        return true;
    }
};

// Rebuild K_{a,b,c} from scratch. Use only the returned vertex lists.
bool check(int k, int a, int b, int c, const vector<Search::Word> &words) {
    int n = a + b + c;
    auto part = [=](int v) { return (v >= a) + (v >= a + b); };
    vector<vector<bool>> needed(n, vector<bool>(n));
    for (int v = 0; v < n; v++)
        for (int u = 0; u < v; u++)
            needed[u][v] = (part(u) != part(v));
    for (auto &cycle : words) {
        if (int(cycle.size()) != 2 * k + 1)
            return false;
        vector<bool> seen(n);
        for (int v : cycle) {
            if (v < 0 || v >= n || seen[v])
                return false;
            seen[v] = true;
        }
        int u = cycle.back();
        for (int v : cycle) {
            if (!needed[min(u, v)][max(u, v)])
                return false;
            needed[min(u, v)][max(u, v)] = false;
            u = v;
        }
    }
    for (auto &row : needed)
        for (bool e : row)
            if (e)
                return false;
    return true;
}

bool construct(int k, int a, int b, int c) {
    for (int i = 0; i < 30; i++) {
        Search s(k, a, b, c);
        s.rng.seed(a * 1000000 + b * 1000 + c + 110034 * i);
        if (s.run(750))
            return check(k, a, b, c, s.words);
    }
    return false;
}
int main() {
    for (int k = 4; k <= 10; k++) {
        int bound = (k == 4 ? 20 : 8), cases = 0;
        for (int a = 1; a <= bound; a++)
            for (int b = a; b < 2 * k * a; b += 2)
                for (int c = b; c < 2 * k * a; c += 2) {
                    int edges = a * b + a * c + b * c;
                    if (edges % (2 * k + 1))
                        continue;
                    int n = edges / (2 * k + 1);
                    // At least one AB edge per cycle, at most one visit to
                    // each vertex. The largest degree is b+c.
                    if (n > a * b || b + c > 2 * n)
                        continue;
                    if (!construct(k, a, b, c)) {
                        cerr << "Unverified case " << 2 * k + 1 << " " << a << " " << b << " "
                             << c << endl;
                        return 1;
                    }
                    cases++;
                }
        cout << "Length " << 2 * k + 1 << ", smallest part <= " << bound << ", checked "
             << cases << " decompositions." << endl;
    }
}
