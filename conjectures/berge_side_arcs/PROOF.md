# Berge's strong path partition conjecture when at most one path is much longer than k

D is a finite digraph without loops, k ≥ 1, P a path partition of least k-norm Σ min(|p|, k). A path of P is *long* if it has at least k vertices, and *big* if it has at least
k + 2. N is the set of vertices on the paths that are not long. A **side arc** is an arc u → v with v on a big path, v not its first vertex, and u not the vertex just before v.

**Theorem.** Suppose no directed cycle of D has side arcs into two different big paths of P. Then D has k disjoint stable sets such that each path p of P meets min(|p|, k)
of them. In particular this holds, with no condition on cycles, when at most one path of P has more than k + 1 vertices, and so for every k with 2k + 4 > |V|.

**1. The digraph H** (`Acyclic.lean`). Let A be a largest set of arcs of D that has no side arc, has no directed cycle and contains the arcs of the paths of P. Let H be
A together with the side arcs u → v for which A has no path from v to u. *H has no cycle.* Otherwise take a cycle C of H with distinct vertices. It has a side arc, and all
its side arcs enter one big path p. Let x be the vertex of p on C that comes last along p. Follow C from x to its next vertex z on p, and let y be the vertex before z on C.
All arcs from x to y are in A, because they do not enter p. As z is not after x on p, A has a path z … x … y. So y → z cannot be in A (that would close a cycle in A), and as a
side arc it was left out of H. Contradiction.

**2. Labels** (`Dual.lean`, `Chains.lean`, `Labels.lean`). There are whole numbers a(v) ≥ 0 and b(v) ≤ k with b(w) ≤ a(u) for every arc u → w of H and b(v) ≤ a(v) + 1, such that
b = k at the first vertex of a long path, a = 0 at its last vertex, a(u) = b(v) for consecutive u, v on it, and b = a + 1 on N. To see this, take labels with the four
inequalities and Σ (b − a) largest. By Hall's theorem the pairs with equality contain a perfect matching (if not, change the labels by one along a set that violates Hall's
condition). The matching cuts H into paths, and as H has no cycle this is a path partition Q with k-norm at most Σ (b − a). Along each path p of P the sum of b − a is at most
min(|p|, k). As P is optimal, everything is an equality.

**3. Labels never go up on a path with k or k + 1 vertices** (`Classes.lean`). There Σ (b − a) = k, with at most k + 1 terms, each at most 1. So no term is negative: b(v) ≥ a(v), and a(v) is
the label b of the next vertex.

**4. The sets** (`Classes.lean`, `Proof.lean`). Set number e (1 ≤ e ≤ k): on every long path the last vertex with b ≥ e, and the vertices of N with b = e. On a long path, a drops by
at most one below b, so that last vertex has b = e and a = e − 1; so the k sets are disjoint and a long path meets them all. Along a short path b goes down strictly, so its
vertices are in different sets.

**5. No arc inside a set.** Let y → z be an arc of D with both ends in set e. It is not in H, since a(y) = e − 1 < b(z). If it is a side arc, A has a path from z to y by the choice of
H. If not, A has one because A is largest. Follow this path from z. All later vertices have b < e and a < e, and on a long path all vertices behind them too. Indeed an arc u → v of A with
a(u) < e has b(v) < e, and v is the next vertex on the same long path, or in N, or the first vertex of a long path (impossible, since b = k ≥ e there), or on a path with k or k + 1
vertices, where b never goes up. So b(y) < e. Contradiction. ∎
