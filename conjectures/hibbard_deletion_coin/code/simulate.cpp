// Average depth of a binary search tree after long random updates, when the deletions take turns between the two
// sides, or a coin chooses the side of each deletion.
//   g++ -O2 -std=c++17 simulate.cpp -o simulate && ./simulate <n> <rule> <repetitions>
//   rule 0: Hibbard's rule, always the same side; rule 1: a fair coin between Hibbard's rule and its mirror image;
//   rule 2: the coin only if both subtrees are nonempty, otherwise the only subtree moves up;
//   rules 3 and 4: as rules 1 and 2, but the sides take turns (right, left, right, ...) in place of the coin.
// Builds a tree from n random keys, then does 3 n^2 updates (delete a random key, insert a new random key).
// Prints the average depth at the start, and at the end (mean over the second half of the updates).
#include <cstdio>
#include <cstdlib>
#include <random>
#include <utility>
#include <vector>
using namespace std;

struct Node { double key; int child[2]; };       // child[0] is the left one, child[1] the right one
vector<Node> node;
vector<int> freeNodes;
int root;
mt19937_64 rng;
int turn = 0;                                    // the side of the last deletion, when they take turns

double randomKey() { return uniform_real_distribution<double>(0, 1)(rng); }

void insertKey(double k) {
  int *p = &root;
  while (*p >= 0) p = &node[*p].child[k > node[*p].key];
  int v = freeNodes.back();
  freeNodes.pop_back();
  node[v] = {k, {-1, -1}};
  *p = v;
}

// side 1: the next larger key takes the place of k; side 0: the next smaller one
void deleteKey(double k, int rule) {
  int side = rule == 0 ? 1 : rule <= 2 ? int(rng() >> 63) : (turn = !turn);
  int *p = &root;
  while (node[*p].key != k) p = &node[*p].child[k > node[*p].key];
  int v = *p;
  if ((rule == 2 || rule == 4) && node[v].child[!side] < 0) side = !side;
  if (node[v].child[side] < 0) { *p = node[v].child[!side]; freeNodes.push_back(v); return; }
  int *q = &node[v].child[side];
  while (node[*q].child[!side] >= 0) q = &node[*q].child[!side];
  int s = *q;
  node[v].key = node[s].key;
  *q = node[s].child[side];
  freeNodes.push_back(s);
}

double averageDepth(int n) {
  double sum = 0;
  vector<pair<int, int>> stack{{root, 0}};
  while (!stack.empty()) {
    auto [v, d] = stack.back();
    stack.pop_back();
    if (v < 0) continue;
    sum += d;
    stack.push_back({node[v].child[0], d + 1});
    stack.push_back({node[v].child[1], d + 1});
  }
  return sum / n;
}

int main(int argc, char **argv) {
  if (argc < 4) { fprintf(stderr, "usage: simulate <n> <rule> <repetitions>\n"); return 1; }
  int n = atoi(argv[1]), rule = atoi(argv[2]), reps = atoi(argv[3]);
  rng.seed(1000003ull * n + rule);
  double start = 0, end = 0;
  for (int r = 0; r < reps; r++) {
    node.assign(n, {});
    freeNodes.clear();
    for (int i = 0; i < n; i++) freeNodes.push_back(i);
    root = -1;
    turn = 0;
    vector<double> key(n);
    for (double &k : key) insertKey(k = randomKey());
    start += averageDepth(n);
    long long T = 3LL * n * n, every = T / 200;
    double sum = 0;
    int count = 0;
    for (long long t = 1; t <= T; t++) {
      int j = int(rng() % n);
      deleteKey(key[j], rule);
      insertKey(key[j] = randomKey());
      if (2 * t > T && t % every == 0) sum += averageDepth(n), count++;
    }
    end += sum / count;
  }
  printf("n = %d, rule %d: start %.2f, end %.2f\n", n, rule, start / reps, end / reps);
}
