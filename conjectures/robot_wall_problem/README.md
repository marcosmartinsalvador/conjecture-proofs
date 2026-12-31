# A blind robot crosses unknown ground with an n^o(1) detour

**Theorem.** There is a constant C such that for every n ≥ 3 some robot that tosses coins reaches a vertical line at distance n with probability 1, past any finite set of unknown boxes with sides at least 1, and its expected walk is at most exp(C·√(log n · log log n)) times the shortest route. In particular, for every c > 0 the ratio O(nᶜ) can be reached, so no lower bound Ω(nᶜ) holds.

**Checked in Lean, in full.** Berman, Blum, Fiat, Karloff, Rosén and Saks (1996) gave O(n^(4/9) log n) and asked whether the best ratio is "something like O(log n)" or at least nᶜ. This is a partial answer: it excludes nᶜ, and whether a power of log n is enough stays open. The proof and the Lean version were made with Claude.

**Read:** [idea of the proof](#idea-of-the-proof) · [the proof in words](PROOF.md) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

**How to cite.** Marcos Martín Salvador, "A blind robot crosses unknown ground with an n^o(1) detour", conjecture-proofs, 31 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/robot_wall_problem>.

| | |
|---|---|
| Kind | Partial result: no power of n is needed; whether a power of log n is enough stays open |
| Outcome | Upper bound exp(O(√(log n · log log n))), down from O(n^(4/9) log n) |
| Source | [P. Berman, A. Blum, A. Fiat, H. Karloff, A. Rosén, M. Saks, "Randomized robot navigation algorithms", SODA 1996, pp. 75–84](https://zbmath.org/871902), Introduction |
| Machine check | **Yes.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem above, with no assumption. See [machine check](#machine-check) |
| Review | The Lean statement was compared with the paper by a separate session that did not write it (31 December 2026) |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

A robot has to reach a long wall. The ground in between is full of boxes that it cannot see: it learns of a box only by bumping into it, and then it must go around, up or down, without knowing which way is shorter. How much longer than the best route does it have to walk?

If the robot follows a fixed plan, somebody who knows the plan can place the boxes so that it walks about √n times too far, where n is the distance to the wall. That was settled around 1990. A robot that tosses coins is harder to fool. In 1996 a plan with coins was found that is off by at most about n^(4/9), a little better than √n, and its authors asked what the truth is: something as small as log n, or still some fixed power of n?

This page excludes the second possibility. There is a plan with coins whose detour grows more slowly than n^0.1, than n^0.01, and than any other fixed power of n.

**What is not proved.** The exact answer. [A second page](../robot_wall_lower_bound/) shows that log n is too little; whether a power of log n is enough stays open. And only the wall is treated, not reaching a given point.

## The statement as printed

Berman, Blum, Fiat, Karloff, Rosén and Saks (1996), Introduction:

> An obvious open question is whether the best competitive ratio achievable is something like O(log n) as is suspected to be the correct answer for that simpler case, or whether there is an Ω(nᶜ) lower bound.

The "simpler case" is a robot that is shown all boxes to its left as it goes. The competitive ratio is the largest value, over all scenes, of the expected distance walked divided by the length of a shortest route.

## What is proved

`Claim` ([`Statement.lean`](Statement.lean)) has two parts: for every c > 0 there is C such that the ratio C·nᶜ can be reached for all n ≥ 1; and there is C such that exp(C·√(log n · log log n)) can be reached for all n ≥ 3. The second part gives the first.

- **The scene.** Finitely many rectangles parallel to the axes, both sides at least 1, with disjoint interiors, fixed before the robot tosses its coins. The robot is a point; it may walk along a box and squeeze between two that touch.
- **The robot.** It gives commands: walk in one of the four directions, up to some distance, if it likes with a hand on the box beside it. All it ever learns is how far each command took it. In the papers the robot may learn more, so the theorem is stronger. It may use n, and it always knows how far it has moved.
- **The ratio r can be reached** if one robot, in every scene, arrives with probability 1 and has expected length at most r times the length of any continuous path from the start to the line x = n that avoids the boxes.

[`Sanity.lean`](Sanity.lean) proves small facts about the definitions: with no box the robot goes as far as it wants, one square stops it at the right place, a hand on the square leads to its corner, and no robot needs less than n on average.

## Idea of the proof

**Strips as slot machines.** Cut the ground into horizontal strips. In some of them the way ahead closes again and again; in the strip where the best route runs it rarely does. The robot does not know which strip that is, and it learns something about a strip only while it is there. That is the problem of the gambler in front of many slot machines, some of them bad all the time. A known way to play is to keep a weight for each machine, to choose at random by weight, and to make the weight of a machine smaller each time it fails.

**Strips in strips.** To walk inside a strip, do the same with thinner strips, and so on. Each step costs a factor of about log n; besides that, a power of the number κ of strips is paid only once. With κ = exp(√(log n · log log n)) only about √(log n / log log n) steps are needed, and all the factors together are exp(O(√(log n · log log n))).

**When the best route moves.** The best route can change strips as well. The strips overlap, and the bookkeeping mixes neighbouring strips smoothly according to the height of the route, so a movement of the route costs the robot only in proportion to its length. The robot plans with windows of all lengths 1, 2, 4, …: when a plan fails for a long window, it tries the two halves.

The proof is written out in [`PROOF.md`](PROOF.md).

## Machine check

The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on 31 December 2026
(`tools/check_lean.sh robot_wall_problem --trusted-ref origin/main`), printed:

```
ACCEPTED  slug=robot_wall_problem  result : Claim  (Claim as defined in conjectures/robot_wall_problem/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 7df5f354f278ff25   proof sha256: a4f54b7b7b0eaa0d   files:Statement Prog Geometry Moves Weights Level Expect Loop Route Main Choice Explicit Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: 3dded3a8023e56e3 (same as origin/main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

`REVIEW.md` in the last line is a review file in the repository where the work was done. This output says that Lean's kernel accepts `result : Claim` with the three standard axioms only. Whether `Claim` says what the theorem above says is a judgement made by reading [`Statement.lean`](Statement.lean).

## Is it new?

**Fairly sure.** Nobody was found with a bound below O(n^(4/9) log n) for the blind robot with coins.

**What was searched**, on 30 and 31 December 2026, before the work, after it, and once more by the session that reviewed it: arXiv, aiXiv, zbMATH Open, OpenAlex, DataCite, Zenodo, Hexagon and GitHub, under the names of the problem (wall problem, robot navigation, unknown obstacles, shortest paths without a map); the titles of the works that cite the 1996 paper or the paper of Blum, Raghavan and Schieber in OpenAlex; and the public collections and registries of machine-found proofs listed in [the prior-art note](../../docs/prior-art.md). Most of it was read by title only. Opened were the two papers named, J. Mitchell's survey on shortest paths (2000), and the one recent paper that cites them on unknown obstacles (arXiv 2607.11203, 2026), which is about another question.

**Earlier work, credited here.**

| Statement | Who | When |
|---|---|---|
| A robot without coins cannot do better than order √n | C. Papadimitriou, M. Yannakakis | 1989 |
| √n is reached without coins; with coins, 2^O(√(log n · log log n)) for a robot that is shown more of the scene (their section 8), a bound of the same form as ours | A. Blum, P. Raghavan, B. Schieber | 1991, 1997 |
| Ω(log log n) with coins | H. Karloff, Y. Rabani, Y. Ravid | 1991, 1994 |
| Ω(log k / log log k) for the k-server problem on k + 1 equally spaced points of a line, "which corresponds to a natural motion-planning problem" | A. Blum, H. Karloff, Y. Rabani, M. Saks | 1992, 2000 |
| O(n^(4/9) log n) for the blind robot with coins, and the question | P. Berman, A. Blum, A. Fiat, H. Karloff, A. Rosén, M. Saks | 1996 |

**Not searched, or not readable:** MathSciNet; DBLP, which refuses automatic reading; the full text of the papers of 1991 to 2000 on lower bounds (only their abstracts were read); one GitHub repository that is no longer there (aadrianvv/kiwi-math-slopdrop); a few queries that Zenodo refused. If you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the statement. [`Proof.lean`](Proof.lean) and the files that it imports: the proof.
- [`Sanity.lean`](Sanity.lean): facts about the definitions, not used by the proof.
- [`PROOF.md`](PROOF.md): the proof in words, with the names of the Lean files.
- [`result.json`](result.json): the data behind this result's entry in the catalogue.
