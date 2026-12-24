// Average depth of a binary search tree after long random updates.
//   g++ -O2 -std=c++17 simulate.cpp -o simulate && ./simulate <n> <rule> <repetitions>
//   rule 0: Hibbard's rule; rule 1: the textbook variant.
// Builds a tree from n random keys, then does 3 n^2 updates (delete a random key, insert a new random key).
// Prints the average depth at the start, and at the end (mean over the second half of the updates).
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
using namespace std;

struct Node { double key; int left, right; };
vector<Node> node;
vector<int> freeNodes;
int root;
mt19937_64 rng;

double randomKey() { return uniform_real_distribution<double>(0, 1)(rng); }

void insertKey(double k) {
  int *p = &root;
  while (*p >= 0) p = k < node[*p].key ? &node[*p].left : &node[*p].right;
  int v = freeNodes.back();
  freeNodes.pop_back();
  node[v] = {k, -1, -1};
  *p = v;
}

void deleteKey(double k, bool textbook) {
  int *p = &root;
  while (node[*p].key != k) p = k < node[*p].key ? &node[*p].left : &node[*p].right;
  int v = *p;
  if (node[v].right < 0) { *p = node[v].left; freeNodes.push_back(v); return; }
  if (textbook && node[v].left < 0) { *p = node[v].right; freeNodes.push_back(v); return; }
  int *q = &node[v].right;                      // the next larger key takes the place of k
  while (node[*q].left >= 0) q = &node[*q].left;
  int s = *q;
  node[v].key = node[s].key;
  *q = node[s].right;
  freeNodes.push_back(s);
}

double averageDepth(int n) {
  vector<pair<int, int>> todo{{root, 0}};
  double sum = 0;
  while (!todo.empty()) {
    auto [v, d] = todo.back();
    todo.pop_back();
    if (v < 0) continue;
    sum += d;
    todo.push_back({node[v].left, d + 1});
    todo.push_back({node[v].right, d + 1});
  }
  return sum / n;
}

int main(int argc, char **argv) {
  if (argc < 4) { puts("usage: simulate <n> <rule 0|1> <repetitions>"); return 1; }
  int n = atoi(argv[1]), rule = atoi(argv[2]), reps = atoi(argv[3]);
  double start = 0, end = 0;
  long samples = 0;
  for (int r = 0; r < reps; r++) {
    rng.seed(1000 * n + r);
    node.assign(n + 2, {});
    freeNodes.clear();
    for (int i = n + 1; i >= 0; i--) freeNodes.push_back(i);
    root = -1;
    vector<double> keys(n);
    for (auto &k : keys) { k = randomKey(); insertKey(k); }
    start += averageDepth(n);
    long T = 3L * n * n;
    for (long t = 1; t <= T; t++) {
      int i = rng() % n;
      deleteKey(keys[i], rule == 1);
      keys[i] = randomKey();
      insertKey(keys[i]);
      if (t > T / 2 && t % (T / 40) == 0) { end += averageDepth(n); samples++; }
    }
  }
  end /= samples;
  printf("n=%d rule=%d  start %.2f  end %.2f  end/sqrt(n) %.3f\n", n, rule, start / reps, end, end / sqrt(n));
}
