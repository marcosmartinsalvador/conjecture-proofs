# Symmetric deletions keep the average depth of order log n, by turns or with a coin

**Theorem** (`Statement.lean`, whole proof in Lean). There are constants 0 < c < C such that for all n >= 2 and all T >= 0: insert n keys in random order in an empty search tree, then T times delete a random key and insert a
new random key; all orders of the n + T keys are equally likely. The sides of the deletions *take turns* (right, left, right, ..., or left first), or a fair coin chooses each of them. Then c log n <= expected average depth of a key <= C log n, in each of the three cases.
This holds for both rules: (1) *the side counts always:* Hibbard's rule or its mirror image in full; (2) *the textbook rule* (Knuth's form): if one subtree is empty, the other one moves up; only with two subtrees the side chooses the next larger or the next smaller key. (By turns the side changes after every deletion, also after one that did not need it.)

Sections 1 to 7 prove rule (1), section 8 rule (2). Section 0 says how turns and coins are one proof. This page is a map of the proof; the names in brackets are the Lean files, where every step is written out.

## 0. Turns and coins at once
Every update goes to the right with a chance p, and the update after it with the chance 1 - p (`Way`). A fair coin is p = 1/2, and taking turns is p = 1 or p = 0. All bounds below are uniform in p. "The side of the coin" means this side. The mirror image exchanges p and 1 - p. Three steps need more than for a coin:
- *No drift:* the mirror image only gives x(p, w) = -x(1 - p, w) for the drift x with fresh keys. But one update moves little: x(p, w + 1) = (1 - 1/n) x(1 - p, w) + O(1/n) if it is the first one, and x(p, w + 1) = x(p, w) + O(1/n) if it is the last one. So x = O(1/n) (`Sym`, `Drift`).
- *Two walkers meet:* a walker whose side has no chance now has it one update later. So take two updates in a row and compare "hop to one side" with "refresh a slot, then hop to the other side" (`Jump`, `Apart`, `Twice`, `Chance`).
- *No contact for a long time:* the same wait of one update, with two bounds in place of one, for the two phases (`Alive`, `Alive2`).

## 1. From trees to walkers
- Give every key a *stamp*: the time of its insertion. If x is deleted and the key y chosen by the coin replaces it, y gets the older of the two stamps. Then the tree is always the "oldest on top" tree, and v is an ancestor of i exactly when v
  has the oldest stamp among the keys from i to v (`Trees`, `Link`). So the sum of the depths is at most the number of pairs (i, v), v on the right of i or on the left, such that v is oldest from i to v. By symmetry count the right side only (`Order`).
- Seen from a time s, the old stamps are *walkers*: one starts on each key, and it hops to the next key on the side of the coin when its key is deleted. Walkers on the same key stay together, and they never change order (`Stamps`, `Next`).
- Independent keys: slot j holds a uniform one of the places n a + j, a < M, on a circle of length n M; so there are no ties. For M >= 2 (n + T)^2 the count over all orders is at most twice the count on this grid (`Order`). At the end M = 2 (n + T)^2.

## 2. What is known about the other keys
Reveal only the walkers' paths. Then the other slots stay independent, slot j uniform on some set A_j. Let c_j = 1 - |A_j|/M and D = sum of the c_j. One hop adds at most an exponential variable of mean 1 to D, and an update refreshes a random slot; so
all moments of D stay bounded, also exponential ones (`Search`, `Hop`, `Step`, `Moments`). This is the replacement for the assumption "all hops look alike", which is false. Below, M is the unit of length (mean distance of neighbours) and t = sqrt(w/n + 1) for w updates.

## 3. One walker
- *No drift, up to a constant* (`Sym`, `Drift`): the expected displacement in w updates is at most C(1 + D), for every w. With D = 0 it is 0 by the mirror image. A uniform key is a mixture of "uniform on A_j" and "uniform on the rest", so for small D
  the drift is at most a constant times D times the largest drift. With chance e^(-2K) the walker's own slot rests for Kn updates while D shrinks by e^(-K). Together the best constant contracts.
- *Speed* (`Speed`): the expected square of the displacement is at most C(t^2 + D^2).

## 4. Two and three walkers
- *Two walkers meet* (`Pair` to `Chance`): the chance that x < y have not met after w updates is at most C (y - x + 1 + D)/t. The expected final distance is a martingale that is >= 0; it moves by at least a constant when one of the two hops, because two walkers
  started from the two neighbours of x end apart by a constant on average; then a concave function of it gives the bound.
- *A third walker does not notice* (`Three` to `Ready`): E[(displacement of u)^2; x and y have not met] <= C t (y - x + 1 + D^2). Halve the time: (a+b)^2 <= (1+e) a^2 + (1+1/e) b^2, and (1+e)/sqrt 2 < 1.

## 5. Counting pairs by the age of v
Cut the ages, counted back from the end, at w_0 = 0, w_(k+1) = 2 w_k + n. For the ages between w and w' <= 2w + n (`Window`, `Ages`):
- Let v hold such an age. Look at the walkers from the keys at the time w before the end; let a be the last one that ends on v. The next one, a+, ends elsewhere, or a is the last key of all (this costs n pairs once).
- Cut the line at the n points kM. For the last cut z before a take the walker that starts at the first key after z already at the time w' before the end. If it ends between z and v it holds an older age, and only the i after it count. The number of keys up to
  there is of order v - z on average. So a contributes at most the number of keys in a window of length 4tM to the left of v (`nearF`), plus, for each cut z further than tM to its left whose walker went at least a third of the way to v, a term of order (v - z)/M (`farF`),
  always on the event that a and a+ have not met. The speed bound with the third-walker bound makes the second term summable over z, uniformly in a.
- Averaged over all keys a: at most C n pairs for each window (`Reveal`, `Cell`, `wset_av`).

Ages beyond n^3 updates: every surviving v costs at most n pairs, and the expected number of survivors is at most 1 + n C/t with t >= n, so again C n pairs (`old_av`). There are at most 2 log2 n + 3 windows up to n^3.

## 6. The first n keys
If v still has a stamp from the first n insertions, relabel the slots at random (`Start`): for each i, the stamps that count are records of a random order of the walkers' starting keys, so there are at most 1 + 1/2 + ... + 1/n of them on average.

## 7. The ends
Sum: O(n) for each of O(log n) windows and n(1 + log n) for the first keys. For n < 4 * 10^7 + 4 use that the average depth is at most n. The lower bound holds for every tree with n >= 2 keys: average depth >= (log n)/5 (`Bounds`, `Proof`).

## 8. The textbook rule
**Stamps** (`Trees`, `StampsT`). Deleted key x: if one of its two neighbours is older or missing, one of its subtrees is empty, and the stamp of x vanishes. Otherwise a fair hop, as before. With the same coins a stamp is never older than under rule (1), and a stamp that survives has followed the path
of a fair walker. So in the count of pairs (i, v) of section 5 nothing changes on the side of v: the walkers of a and a+ are fair and have not met. New is only that an *older* stamp must be found near a given place z: stamps can vanish, so the old stamp at z may be gone.

**The pair (U, V)** (`Rule`, `Pairs`, `PairRun`, `Envelope`). Let W follow a stamp, and jump to the older neighbour when it vanishes. Let U start where W starts and V at the next key on the side e. Both do fair hops, except at a *contact*, when there is no key between them: if the key of U is
deleted, they move to (V, next key after V); if the key of V is deleted and the coin points to U, they move to (U, next key after V). Every update keeps this: W is not beyond U, and no stamp between U and V is older than W. With one pair for each side, W stays between the two V. So V alone bounds the place
of an old stamp.

**How far V goes** (`After` to `Stay2`). Only contacts push V, by O(1 + D) on average each.
- From a gap g, the chance that after s updates there was no contact and the two have not met is at most C (g + 1 + D)/t, as in section 4 (`Kill`, `First`, `Contact`).
- The chance of no contact at all, and of not having met, is at least c exp(-4 D)/t: the fair gap has mean about g and second moment at most C t (g + exp(D/8)) (`Gap2`, `Alive`, `Alive2`).
- These two give: the expected number of contacts in w updates is at most C t (`Occup`).
- The expected later place of V under the fair rule is a martingale up to the contacts, and one update changes it with a variance of order 1/n (`Var`). So E (V - start)^2 <= C t^2, also when V stops at the end of the line, and weighted with an exponential in D (`Chain`, `Stay`, `Weigh`).

**Four walkers** (`Comp`, `Four`). E [(way of V)^2; the walkers of a and a+ have not met] <= C t (gap of a and a+ + 1 + D^2), by halving the time as in section 4.

**Counting** (`Count4` to `Cell4`, `CountS`, `AgesT`). Section 5 again, with V in the place of the old walker: at most C n pairs for each window of ages. The ages beyond n^3 updates cost at most C n pairs, because there are not more survivors than under rule (1) (`FirstT`).

**The first n keys** (`Sparse`, `SparseFar`, `SparseSum`, `FirstT`). The relabelling of section 6 fails, because stamps vanish. Instead cut the first keys into the groups q <= stamp < 2q (or 2q + 1). Only the first 2q slots matter for one group; their keys lie n/q apart in units of M, and the older stamps are
at the keys of the first q slots. Section 5 with this longer unit gives at most C n pairs for each group, with the same C for all q, and there are log2 n + 1 groups.

## What it does not cover
That the average depth falls *below* that of a fresh random tree, which is what the tests show. And, for the textbook rule by turns, the variant in which the side changes only after a deletion with two subtrees.
