# A blind robot needs more than (log n)^c for every c < 2

**Theorem.** For every c < 2 and every C the following holds for all large n. No robot that tosses coins, and feels boxes only by touching them, reaches a vertical line at distance n, past every finite set of unknown boxes with sides at least 1, with an expected walk of at most C·(log n)ᶜ times the shortest route. In particular the ratio O(log n) cannot be reached.

**Checked in Lean, in full.** Berman, Blum, Fiat, Karloff, Rosén and Saks (1996) asked whether the best ratio is "something like O(log n)" or at least nᶜ. Together with [a robot whose ratio is n^o(1)](../robot_wall_problem/), it is neither O(log n) nor a power of n. A power of log n is still possible. The lower bound known before was of order log log n. The proof and the Lean version were made with Claude.

**Read:** [idea of the proof](#idea-of-the-proof) · [the proof in words](PROOF.md) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

**How to cite.** Marcos Martín Salvador, "A blind robot needs more than (log n)^c for every c < 2", conjecture-proofs, 31 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/robot_wall_lower_bound>.

| | |
|---|---|
| Kind | Partial result: O(log n) is not enough; whether a power of log n is enough stays open |
| Outcome | Lower bound (log n)^(2−o(1)), up from order log log n |
| Source | [P. Berman, A. Blum, A. Fiat, H. Karloff, A. Rosén, M. Saks, "Randomized robot navigation algorithms", SODA 1996, pp. 75–84](https://zbmath.org/871902), Introduction |
| Machine check | **Yes.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem above, with no assumption. See [machine check](#machine-check) |
| Review | The Lean statement was compared with the paper by a separate session that did not write it (31 December 2026) |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

A robot has to reach a long wall. The ground in between is full of boxes that it cannot see: it learns of a box only by touching it. It may toss coins, so nobody can plan the boxes against its exact way. How much longer than the best route does it have to walk?

In 1996 two answers seemed possible: a detour factor of about log n, or some fixed power of n, where n is the distance to the wall. [The other page](../robot_wall_problem/) shows that no fixed power of n is needed. This page shows that log n is too little: there is ground on which every such robot walks, on average, more than (log n)^1.9 times too far, or (log n)^1.99 times, once n is large.

**What is not proved.** The exact answer. It lies between (log n)^(2−ε) and exp(C·√(log n · log log n)), and a power of log n is still possible. The theorem is about a robot that feels and does not see. It says nothing about the simpler case in the quotation below, where all boxes to the left of the robot are shown to it, nor about a robot with eyes.

## The statement as printed

Berman, Blum, Fiat, Karloff, Rosén and Saks (1996), Introduction:

> An obvious open question is whether the best competitive ratio achievable is something like O(log n) as is suspected to be the correct answer for that simpler case, or whether there is an Ω(nᶜ) lower bound.

The "simpler case" is a robot that is shown all boxes to its left as it goes. The competitive ratio is the largest value, over all scenes, of the expected distance walked divided by the length of a shortest route.

## What is proved

`Claim` ([`Statement.lean`](Statement.lean)): for every c < 2 and every C there is n₀ such that for all n ≥ n₀ the ratio C·(log n)ᶜ can be reached by neither of two kinds of robot.

- **The scene.** Finitely many rectangles parallel to the axes, both sides at least 1, with disjoint interiors, fixed before the robot tosses its coins. The robot is a point; it may walk along a box and squeeze between two that touch.
- **The first robot** (`Reachable`) is the one of [the other page](../robot_wall_problem/): it gives commands, and learns only how far each command took it.
- **The second robot** (`ReachableByAny`) is stronger. It may follow any path of speed at most 1, its coins may be any probability space, and it knows the whole of every box that it has touched. The robot of the 1996 paper also learns, when it hits a box, on which side the nearest corner is; so it is one of these.
- **The ratio r can be reached** if one robot, in every scene, has expected length (for the second robot: expected time) at most r times the length of any continuous path from the start to the line x = n that avoids the boxes. The robot may depend on n.

The paper measures the shortest route along the axes. That changes the ratio by a factor of at most √2, which does not matter here.

[`Sanity.lean`](Sanity.lean) proves two facts about the definitions: every robot of the first kind with fixed choices gives one of the second kind, and no robot of the second kind is at the wall before time n.

## Idea of the proof

**Two sides, one a little worse.** Take two long strips next to each other. Along both, obstacles stand at random places, and in one strip, chosen by a hidden coin, there are a little more of them. The best route runs in the better strip. The robot can only learn which one that is by going back and forth, and each change of strip costs a lot.

**Hiding the difference.** How many obstacles there are changes along the way, in both strips together, following a random walk that moves on many scales at once. Whoever stays in one strip learns nothing, because the change could come from the walk; and each change of strip tells very little. This walk comes from O. Dekel, J. Ding, T. Koren and Y. Peres, who used it for a gambler with slot machines who pays for every change of machine.

**Strips in strips.** Each obstacle is itself a smaller copy of the whole construction. On every level the robot loses a small factor against the best route. In the final choice of numbers, up to powers of j, this factor is about 1 + 1/2ʲ, there are about 2ʲ levels, and log n is about 2ʲ. The factors multiply to 4ʲ/j up to a constant, that is (log n)² up to powers of log log n.

**Why the robot cannot cheat.** All boxes have width 1. With wide boxes the robot could walk along their edges past everything. The proof exchanges the two strips and shifts the random walk at the same time, so that the robot feels exactly the same; therefore, unless it changes strips very often, it is in the worse strip for a fixed share of the way.

The proof is written out in [`PROOF.md`](PROOF.md).

## Machine check

The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on 31 December 2026
(`tools/check_lean.sh robot_wall_lower_bound --trusted-ref origin/main`), printed:

```
ACCEPTED  slug=robot_wall_lower_bound  result : Claim  (Claim as defined in conjectures/robot_wall_lower_bound/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 5a2dfa2a4e94390d   proof sha256: 0d2981eef287ffe5   files:Statement Swap Info Walk1 Walk2 Walk3 Content Line Boxes Path1 Agree Robot Step Charge Path2 Runs Cut Law Top1 Top2 Top3 Top4 Tower Good Derand Params Asym Core Strong Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: 3dded3a8023e56e3 (same as origin/main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

`REVIEW.md` in the last line is a review file in the repository where the work was done. This output says that Lean's kernel accepts `result : Claim` with the three standard axioms only. Whether `Claim` says what the theorem above says is a judgement made by reading [`Statement.lean`](Statement.lean).

## Is it new?

**Fairly sure.** Nobody was found with a lower bound above order log log n for the wall problem.

**What was searched**, on 30 and 31 December 2026, before the work, after it, and once more by the session that reviewed it: arXiv, aiXiv, zbMATH Open, OpenAlex, DataCite, Zenodo, Hexagon and GitHub, under the names of the problem (wall problem, robot navigation, unknown obstacles, shortest paths without a map, task systems on a line, layered graph traversal); the titles of the recent works that cite the 1996 paper, the paper of Blum, Raghavan and Schieber, or that of Karloff, Rabani and Ravid in OpenAlex; and the public collections and registries of machine-found proofs listed in [the prior-art note](../../docs/prior-art.md). Most of it was read by title only. The nearest recent papers were opened, among them the one of Bubeck, Coester and Rabani in the table.

**Earlier work, credited here.**

| Statement | Who | When |
|---|---|---|
| Ω(log log n) for the wall problem with coins | H. Karloff, Y. Rabani, Y. Ravid | 1991, 1994 |
| Ω(log k / log log k) for the k-server problem on k + 1 equally spaced points of a line, "which corresponds to a natural motion-planning problem" | A. Blum, H. Karloff, Y. Rabani, M. Saks | 1992, 2000 |
| O(n^(4/9) log n) for the blind robot with coins, and the question | P. Berman, A. Blum, A. Fiat, H. Karloff, A. Rosén, M. Saks | 1996 |
| The random walk on many scales that hides a small difference from a player who pays for each change ([arXiv 1310.2997](https://arxiv.org/abs/1310.2997)) | O. Dekel, J. Ding, T. Koren, Y. Peres | 2014 |
| Order log k for task systems on every space of k points, and order (log k)² on some special ones that are not lines ([arXiv 2211.05753](https://arxiv.org/abs/2211.05753)) | S. Bubeck, C. Coester, Y. Rabani | 2023 |

**Not searched, or not readable:** MathSciNet; DBLP, which refuses automatic reading; the full text of the papers of 1991 to 2000 on lower bounds (only their abstracts were read); one GitHub repository that is no longer there (aadrianvv/kiwi-math-slopdrop); a few queries that Zenodo did not answer. If you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the statement. [`Proof.lean`](Proof.lean) and the files that it imports: the proof.
- [`Sanity.lean`](Sanity.lean): facts about the definitions, not used by the proof.
- [`PROOF.md`](PROOF.md): the proof in words, with the names of the Lean files.
- [`result.json`](result.json): the data behind this result's entry in the catalogue.
