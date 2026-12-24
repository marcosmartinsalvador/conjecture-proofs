# Random updates with Hibbard's deletion give average depth of order sqrt(n)

The proof for a reader. The same proof is checked in Lean from start to finish ([`Proof.lean`](Proof.lean)). The left spine, the walkers and the idea of section 5 come from J. Culberson and J. I. Munro
(Algorithmica 5, 1990), who treat a fixed set of keys; there they are called backbone, tags and k-tags.

**Theorem.** There are constants 0 < c < C such that for all n >= 2 and T >= n^2: insert n keys in random order in an empty search tree, then T times delete a random key with Hibbard's
rule and insert a new random key (all relative orders of the n + T keys equally likely). The expected sum of the depths of the n keys lies between c n^(3/2) and C n^(3/2).
**The same holds for the textbook rule** (Knuth's version), which also splices when the left subtree is empty. Sections 1 to 4 do Hibbard's rule and the lower bound for both; section 5 does the upper bound for the textbook rule.

*Model.* n slots hold independent uniform keys in (0, 1). Step t picks a slot sigma_t at random, deletes its key, and puts a new uniform key u_t in the slot. At every time the n keys are independent and uniform.
"Position" = key. (The Lean version puts the keys on a grid {1, ..., M}, leaves out the runs in which two keys are equal, and lets M go to infinity.)

## 1. Trees and the left spine
Sp = keys on the left spine (root, left child, ...). Checked by looking at the four cases:
- *insert y:* Sp gains y if y is the new smallest key, otherwise it does not change;
- *delete x:* Sp does not change if x is not in Sp; if x is in Sp, x is replaced by the next larger key (nothing is added if that key does not exist or is already in Sp).
  With the textbook rule Sp contains at least this set.

For a tree with n keys and IPL = sum of depths, by induction on the tree:
- (1a) IPL >= number of pairs (y, s), y a key, s in Sp, y < s;
- (1b) IPL <= n |Sp| + number of ordered pairs of keys (y, y') with no key of Sp strictly between them.

## 2. Walkers
A walker sits on a key. When that key is deleted it hops to the next larger key; if there is none it leaves (position 1). Walkers that meet stay together, and their order never changes.
By 1, *a walker that starts on a spine key stays on the spine*; the smallest key is always on the spine. Let m_t be the smallest key at time t, and m_t^T the place at time T of the walker that starts on m_t.
Q(t0, T) = { m_t^T : t0 <= t <= T, not gone }.
- (2a) Sp_T contains Q(t0, T).
- (2b) Sp_T is contained in Q(t0, T) together with the places at T of the walkers from Sp_t0 (Hibbard's rule only). The latter are all >= m_t0^T.
- (2c) |Q(t0, T)| <= 1 + number of t in (t0, T] such that a new smallest key X came at t and the walkers from X and from the next key Y are at different places at T (Y not gone).
  *Proof.* Go down from t0 + 1 to t0. If step t0 + 1 brings no new smallest key, m_(t0+1) is where the walker of m_t0 goes, and Q does not change. If it brings one, the walker of m_t0 is on Y, and Q gains at most the place of Y.

## 3. One walker: three estimates
*What is revealed:* the slots chosen, and the path of the walker (or of the two walkers). Given this, the keys in the other slots are independent, and key j is uniform on a set A_j, of length a_j = 1 - c_j:
everything except what the walkers have hopped over since slot j was refilled. Refilling a slot makes A_j everything again. Everything above the (upper) walker always belongs to A_j, so a_j >= 1 - x.
Let g be the next hop of a walker at x, A = 1 - x. P(g > z) = p(z) = prod_j (1 - z/a_j) for z <= A.

**P1 (not too fast).** For 0 <= m <= 1: E (X_w - m)_+^2 <= (x - m + w/n^2)_+^2 + 2w/n^3.
*Proof.* Induction on w. p(z) <= (1-z)^(n-1), so E min(g, A) <= 1/n and E min(g, A)^2 <= 2/n^2. With q = x - m + (w-1)/n^2, one step gives at most q_+^2 + (1/n)(2 q_+/n + 2/n^2) <= (q_+ + 1/n^2)^2 + 2/n^3, and for q < 0 at most 2/n^3.

**P2 (not too slow).** For 0 <= m <= 1: E (m - X_w)_+^2 <= (m - x - w/n^2)_+^2 + (2/n) avg_j(c_j) + C w/n^3 (a walker that has left counts 0).
*Proof.* Induction on w; nothing to prove if x >= m. Let q = m - x - (w-1)/n^2. If q <= 0 the square is 0 after the step too. Let q > 0; note q <= A <= a_j. A hop z turns q^2 into at most (q - z)_+^2, so by summation by parts the
expected loss at a hop is int_0^A p(z) 2(q-z)_+ dz. Since 1 - z/a_j = (1-z) - z h_j with h_j = c_j/(1-c_j), p(z) >= (1-z)^(n-1) - (1-z)^(n-2) z sum h_j. The first part gives at least 2q/n - 2/n^2. The second costs at most
2q sum h_j / (n(n-1)) <= 2 sum c_j / (n(n-1)), because q <= a_j. A step happens at the walker with chance 1/n, so the square goes from q^2 to at most q^2 - 2q/n^2 + (2/n^2) avg c + 2/n^3, and q^2 - 2q/n^2 <= (m - x - w/n^2)_+^2.
Finally E avg c after the step <= (1 - 1/n) avg c + 1/n^2, so (2/n) avg c pays for the term (2/n^2) avg c at a price of 2/n^3.

**P3 (neighbours meet).** Two walkers x < y, f = y - x, phi = f + 1/(n-1). The chance that after w steps they are at different places and the upper one is <= 3/4 is at most C phi sqrt(n^3/w).
*Proof.* (i) *phi does not grow on average* (phi = 0 when they have met or the upper one has left). The upper one hops with p(z) = prod_(n-2 slots) (1 - z/a_j): gain <= int_0^(1-y) p. The lower one has no key within z with chance
>= p(z): loss >= int_0^f p + p(f)/(n-1). And int_f^(1-y) p <= p(f) int_0^1 (1-t)^(n-2) dt = p(f)/(n-1), since (1 - (f+t)/a)/(1 - f/a) = 1 - t/(a-f) <= 1 - t. So the total is <= 0, whatever the A_j are.
(ii) *It moves.* If y <= 3/4 then a_j >= 1/4 and p(1/(8n)) >= 1/2. When the lower one's key is deleted (chance 1/n) phi drops with chance >= 1/2 by at least 1/(8n) (if they meet, by all of phi >= 1/(n-1)). So E (change)^2 on downward moves >= 1/(128 n^3).
(iii) Let h^2 = w0/n^3, G(t) = t(4h - t) for t <= 2h and 4h^2 beyond. By (i), (ii) E G(phi) drops by >= 1/(128 n^3) per step while phi <= h, y <= 3/4. So by induction on w the chance is at most
phi/h + (128 n^3/w0) G(phi) + 1 - w/w0: for w = 0 clear, for phi >= h clear, for y > 3/4 it is 0. At w = w0 this is <= 513 phi/h.

*Starts.* From the smallest key: a first hop from 0, so P1 and P2 hold with x = 0 and avg c = O(1/n) at the start. From the two smallest keys: E phi <= 2/(n-1) + 1/(n-1).

## 4. Consequences at time T >= n^2
**(4a)** For an interval (a, b) in (0, 1), P(no spine key in (a, b)) <= C/(n (b-a)^2). *Proof:* the walker that starts on the smallest key at time T - floor(m n^2), m = (a+b)/2, is on the spine; P1, P2, Chebyshev.
**(4b)** Cut (0, 1) in about sqrt(n) equal cells. All cells hold at most 4 sqrt(n) keys, up to a chance <= C exp(-sqrt(n)) (take E 2^(number of keys in the cell)).
**(4c) E |Sp_T| <= C sqrt(n).** Let t0 = T - n^2 and t1 half way. By (2b) twice, |Sp_T| <= |Q(t1, T)| + |Q(t0, t1)| + (number of keys >= m_t0^T).
 The last one: by P2 with m = 1, E (1 - m_t0^T) <= C/sqrt(n), and by (4b) this is C sqrt(n) keys on average.
 The first two are alike. By P1 the walker from m_t1 is above 3/4 at time T with chance <= C/n, which costs at most n C/n. Otherwise all of Q is below 3/4, and by (2c), P3 and the chance 1/n that a given slot is the smallest one,
 E |Q| <= 1 + sum_(v <= n^2) (1/n) C (3/(n-1)) sqrt(n^3/v) <= C sqrt(n).
**(4d)** The expected number of pairs in (1b) is <= C n^(3/2): two cells at distance k contribute at most 32 n pairs, and only if no spine key is in the cells between them, chance <= C/k^2 by (4a). Sum over sqrt(n) cells and k.

**Upper bound:** (1b), (4c), (4d). **Lower bound:** take windows of width K/sqrt(n) in (1/2, 3/4), K a big constant; by (4a) each has a spine key with chance >= 1/2, so at least c sqrt(n) spine keys above 1/2 on average; at least n/4 keys are below 1/2 up to
a chance 4/n; now (1a). For small n use IPL >= n - 1. The lower bound only uses (2a), so it holds for the textbook rule too.

## 5. The upper bound for the textbook rule
The two rules differ only when the deleted key x has an empty left subtree. On the spine that is the smallest key. Then the whole right subtree of x moves up, and its left spine joins Sp: the next key (as before) and
perhaps more keys, all of them below the next spine key. So the new walkers start in the gap between the smallest key and the next spine key. Idea of Culberson and Munro (1990), who did it for a fixed set of keys: such a walker rarely starts far from 0.
Take cells of length 1/q, q about sqrt(n), and the level a = 512/q.
- *Keys below a:* at most 512 cells of at most 4 sqrt(n) keys, up to a small chance. They may all be on the spine.
- *Walkers that cross a:* when a walker hops from below a to above a, it lands on the first key above a. So all of them are among the walkers that start, at some time, on the first key above a. These are counted as in (4c), with "first key above a" in place of "smallest key":
  C sqrt(n) on average. Nothing changes in (2c), P3 and P1, because the keys start uniform and what is revealed is again the stretch from a to the walker.
- *Walkers that start above a:* this needs a deletion of the smallest key (chance 1/n per step) at a time when no spine key lies between the smallest key and a, and gives at most n walkers. Let v = 64 n^2/q and look at the walker that sat on the smallest key v steps ago. It is on the spine, so it
  is above a, or it is the smallest key; in the last case it is below 1/q or there is no key at all below 1/q. The three chances are at most C exp(-n/q): the first by exponential moments as in P1; the second because a walker below 1/2 makes a hop of at least 1/(8n) with chance at least 3/(4n) per
  step, whatever is known about the other keys; the third is (1 - 1/q)^n. As n/q >= sqrt(n)/2, the sum is at most 5000/n^2, so over n^2 steps the expected number of such walkers is at most 5000.
- The v first steps of the last n^2 have no history to look back on, so the window starts v steps later. The walker of the oldest smallest key is then 64 cells behind, which costs 64 cells of keys in (4c).
