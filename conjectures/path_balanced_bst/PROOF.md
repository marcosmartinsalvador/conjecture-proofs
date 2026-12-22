# Path-balanced search trees cost O(log n) per look-up

The whole claim is in Lean (`Statement.lean`, `Proof.lean`). This is the same proof in words, with the same names; the file that holds each
part is given in brackets. lg is the logarithm to base 2.

**Theorem.** There is a constant C such that for every n >= 2, every starting tree on n keys and every sequence of m look-ups, the total number of nodes
on the search paths is at most C (m + n) log n. It does not matter which complete tree is chosen each time.

**Idea.** Sinnamon and Tarjan (arXiv:2307.02772) follow, for each node of a multipass pairing heap, how small it became at its last link, and show that
this number cannot keep growing. Here every key carries such a number as a label, and their time-shifting argument becomes a potential: (square
roots of how unbalanced the nodes are) + (how the labels vary down the tree) - (logarithms of the labels). A search path that turns left and
right does no harm, because the quantities are summed over the list of hanging subtrees from left to right, and turns change its variation by at most a factor 2.

## 1. The potential (`Trees.lean`)

- |T| is the number of keys of T plus 1, so |T| = |left| + |right|. ls T = lg |T|. For a node with children l and r, nu = ls(node) - min(ls l, ls r) >= 1.
- Each node has a real label y with 1 <= y <= max(1, nu/16). An empty tree counts as having label 1. At the start all labels are 1.
- For an edge from a node with ls = f and label y down to a tree T with label t: om = max(0, sqrt(max(f - ls T, y)) - sqrt t).
- Psi = sum over the nodes of [C1 sqrt(nu) + C2 (om of the two edges down) - lg y], with C1 = 36027 and C2 = 4000.
- Psi >= 0, since lg y <= 3 sqrt y - 3 and y <= nu. At the start Psi <= 44027 n lg(n+1).

One look-up cuts the tree T into the nodes on the path and a list L of hanging subtrees D_i, from left to right. Each remembers f_i and x_i, the ls and
the label of the node it hung from. Its excess is e_i = f_i - ls D_i >= 0. For a list L let F(L) = max f_i and E(L) = F(L) - lg(sum of |D_i|).
E(L) >= 0 for every part of L, because all subtrees in it hung below the highest of their parents. Let
- TVf = the total variation of the f_i along the list; TVy = the total variation of sqrt(x_i);
- Df = the sum of sqrt(x_i) over the *deficient* i, those with e_i < 16 x_i; and V = TVy + Df.

## 2. After: building the balanced tree (`After.lean`, numbers in `Reals.lean`)

**Lemma 1.** Let B be a complete tree with k nodes and height h whose empty subtrees are replaced by the list L. The new nodes can be given valid labels so
that, with T' the new tree and t its label,

Psi(T') + C1 sqrt E(L) + C2 max(0, sqrt(max(1, E(L))) - sqrt t)
 <= sum over L of [Psi(D_i) + C1 sqrt(e_i) + C2 om(f_i, x_i, D_i)] - sum over all i but the first of lg(x_i)
 - (k + h) + (k + 1 - (5/4)^h)/2 + (1 - (4/5)^h)(M TVf + 1000 V), where M = 10 * 44027^2.

*Proof*, by induction on B. For a single leaf it is the definition. Let the root of B split L into L1 and L2, with F1, E1, F2, E2, and let J = |F1 - F2|.

1. *Matching.* sqrt E + sqrt(nu' + E) <= sqrt E1 + sqrt E2 + sqrt J, where nu' is the nu of the new node. So the *drop*
   d = sqrt E1 + sqrt E2 + sqrt J - sqrt E - sqrt nu' is at least sqrt(nu' + E) - sqrt nu' >= 0.
2. *New label:* y = max(1, min(E, nu'/16)). If y < max(1, E), then nu' < 16 E, and then sqrt E <= 9 d. Hence lg max(1, E) <= lg y + 27 d
   and sqrt max(1, E) - sqrt y <= 9 d. This is why C1 = 9 C2 + 27.
3. *New edges.* om of the edge down to the tree built from L1 is at most sqrt J plus the max(0, ...) of Lemma 1 for L1, and the same for L2.
4. *Gain.* Let z = x_i for the first i in L2. Then lg max(1, E) >= lg z + 4 - h - 10 sqrt V. If sqrt z <= V this is easy. Otherwise no i in L is deficient, so
   every e_i >= 16 u^2 with u = max(1, sqrt z - V), and as L has at most 2^h members, E >= 16 u^2 - h.
5. *Adding up.* Steps 1 to 4 leave 44027 sqrt J + 10 sqrt V to pay. Now J <= TVf, and a sqrt q <= s + a^2 q / (4 s) with s = (5/4)^(h-1)/8, so
   this is at most a multiple of (5/4)^h, paid by the term (5/4)^h because the children have heights h-1 and at least h-2, plus a multiple of
   (4/5)^h (TVf + V), paid by the change of the last factor. TVf and V of the two halves add up to at most those of L.

## 3. Before: taking the path apart (`Before.lean`, lists in `Lists.lean`)

Let N = ls T = lg(n+1), and W the sum of om over the edges of the path. By induction down the path:

1. sum over L of [Psi(D_i) + C1 sqrt(e_i) + C2 om(f_i, x_i, D_i) - lg x_i] + C2 W <= Psi(T) + C1.
2. TVf <= 2N: the ls on the path only go down, and each value is passed at most twice in the left-to-right order.
3. TVy <= 4W + 2N: the same, where a fall of the label from a node to the next is at most om, and labels are at most N.
4. Df <= 2^16 N. If D_i is deficient and hangs from a node with label y > 1, it is the heavier child, so the path goes on to the lighter one and ls
   falls by nu >= 16 y. If y = 1, then either the same holds or nu < 16, and ls falls by at least 2^(-16). The last node costs at most 2N.

## 4. End (`Proof.lean`)

The term 1000 * 4W is paid by C2 W. Lemma 1 and section 3 give, for a look-up of cost k, k/2 + Psi(T') <= Psi(T) + K lg(n+1) with K about 3.9 * 10^10. Summing
over the look-ups and using Psi >= 0 gives the theorem. The constant is not meant to be good: in experiments the cost of a look-up grows by about 2.5 each time n doubles.

`Checks.lean`: a look-up keeps the keys in order, and every look-up can be carried out.
