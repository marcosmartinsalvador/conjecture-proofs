# With a fair coin, long random updates keep the average depth of order log n

**Theorem** (`Statement.lean`, whole proof in Lean). There are constants 0 < c < C such that for all n >= 2 and all T >= 0: insert n keys in random order in an empty search tree, then T times delete a random key and insert a
new random key; each deletion follows Hibbard's rule or its mirror image as a fair coin says; all orders of the n + T keys are equally likely. Then c log n <= expected average depth of a key <= C log n.

This page is a map of the proof; the names in brackets are the Lean files, where every step is written out.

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

## What it does not cover
Culberson and Munro (1990) use the coin only if both subtrees are nonempty, and otherwise move the only subtree up. In terms of stamps: a stamp also vanishes when just one of the two neighbours is older and the coin points to the other one. So the coin of a walker is not fair near an older walker,
and section 3 does not apply as it stands. In experiments the two versions behave alike.
