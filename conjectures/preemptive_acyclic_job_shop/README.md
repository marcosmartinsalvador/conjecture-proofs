# Job shops with pauses always have schedules of length O(congestion + dilation)

**Theorem.** There is a constant K such that the following holds. Take any job shop in which no job uses a machine twice, with total work at most C on each machine and at most D in each job. If work may be interrupted and continued later, there is a schedule of length at most K · (C + D).

**Checked in Lean, in full.** Every schedule needs at least max(C, D) steps, so this is best possible up to the constant. Leighton, Maggs and Rao proved it in 1988 for operations of length one, a basic theorem on routing packets through a network. For all lengths, Feige and Scheideler (1998) had O(C + D · log log p), where p is the longest operation, and showed that without interruptions it is false. The proof rests on the Komlós conjecture, a theorem since September 2026. It gives existence, not a fast algorithm. The proof and the Lean version were made with Claude.

**Read:** [idea of the proof](#idea-of-the-proof) · [the argument in words](PROOF.md) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean) · [is it new?](#is-it-new)

**How to cite.** Marcos Martín Salvador, "Job shops with pauses always have schedules of length O(congestion + dilation)", conjecture-proofs, 31 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/preemptive_acyclic_job_shop>.

| | |
|---|---|
| Kind | Full resolution (a proof) |
| Outcome | Answered: yes, O(C + D) is always enough |
| Source | [T. Rothvoß, "A simpler proof for O(congestion + dilation) packet routing", arXiv:1206.3718](https://arxiv.org/abs/1206.3718), Section 1.1, on the bound of [U. Feige and C. Scheideler, "Improved bounds for acyclic job shop scheduling", Combinatorica 22 (2002), 361–399](https://doi.org/10.1007/s004930200018) |
| Machine check | **Yes.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem above, with no assumption: the Komlós theorem is proved here too. See [machine check](#machine-check) |
| Review | The Lean statement was compared with the source by a separate session that did not write it (31 December 2026) |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

A factory has machines and jobs. Each job goes through some of the machines in an order of its own, and needs a given time on each. A machine can work on one job at a time. How soon can everything be finished?

Two numbers are obvious lower bounds: C, the total work of the busiest machine, and D, the total work of the longest job. In networks, where jobs are packets and machines are links, they are called *congestion* and *dilation*. Leighton, Maggs and Rao showed that packets of the same size never need more than a constant times C + D steps. This is a classic of the field, because nothing in it depends on the size of the network.

What if the operations have different lengths? If a machine must finish what it has started, C + D is not enough: long operations block short ones (Feige and Scheideler). If work may be interrupted, a constant factor was conceivable, but the best bound still grew, very slowly, with the longest operation. The known proofs go through one time scale after another and lose a little in each.

This page shows that nothing need be lost: a constant times C + D is always enough.

**What is not proved.** The constant in Lean is 66 · 32¹⁹, and no attempt was made to make it small. The theorem says that a schedule exists. Whether this proof can be turned into a fast algorithm was not checked. Job shops in which a job comes back to a machine are not covered.

## The statement as printed

Rothvoß, Section 1.1, where [FS02] is Feige and Scheideler and p<sub>ij</sub> are the lengths of the operations:

> In contrast, if we allow preemption, then even for acyclic job shop scheduling, the makespan can be reduced to O(C + D log log max p<sub>ij</sub>) [FS02] and it is conceivable that even O(C + D) might suffice.

## What is proved

`Claim` ([`Statement.lean`](Statement.lean)) says: there is a natural number K such that for every acyclic job shop, and all C and D with every machine load at most C and every job length at most D, there is a preemptive schedule of length K · (C + D).

- **A job shop** has finitely many jobs. A job is a finite list of operations, each with a machine and a positive whole number of time steps.
- **Acyclic** means that no job uses a machine twice.
- **A preemptive schedule** says for each job and each time step which operation is in work, if any. Every operation gets exactly its time; a machine works on at most one job in a step; and an operation is in work only after all work on the earlier operations of its job. An operation may be interrupted after any step, as often as needed.
- [`Checks.lean`](Checks.lean) proves small facts about these definitions: a schedule is never shorter than a job or than the load of a machine, and a small example with an interruption.

## Idea of the proof

**Windows.** Give every operation a time window that is a large constant times longer than itself, the windows of a job one after the other. If the short operations near a window use only a small part of the machine's time there, then a simple rule finishes everything: *shortest operations first, each in its own window*. So each length only has to be spread evenly at time scales longer than itself.

**Delays.** To spread the work, jobs wait now and then. For every time scale a job is cut into segments, and each segment may choose its own delay. The segments are long enough for all the waiting together to cost only a constant factor.

**One choice for everybody.** The delays are fixed from the longest time scale to the shortest. Random delays would spread the work well on average, but somewhere they fail. The Komlós theorem says that choices with small effects, measured by the sum of squares, can be made so that *every* total stays within a constant of its average, however many totals there are. A segment has small effects because its job meets each machine only once.

**Why the errors do not add up.** At a time scale 2ᵏ times longer than an operation, the error allowed is only about 2⁻ᵏ of the machine's time. So the errors of all scales add up to a constant. The older proofs use the local lemma of Lovász in place of the Komlós theorem, and pay for it at every scale.

[`PROOF.md`](PROOF.md) has the steps with their numbers.

## Machine check

The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on 31 December 2026
(`tools/check_lean.sh preemptive_acyclic_job_shop --trusted-ref origin/main`), printed:

```
ACCEPTED  slug=preemptive_acyclic_job_shop  result : Claim  (Claim as defined in conjectures/preemptive_acyclic_job_shop/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 60688ab0809c2903   proof sha256: 6f6c78cb622e365f   files:Statement Signs Pull Cube Komlos Tent Dens Vector Step Starts Greedy Count Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: 3dded3a8023e56e3 (same as origin/main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

`REVIEW.md` in the last line is a review file in the repository where the work was done. This output says that Lean's kernel accepts `result : Claim` with the three standard axioms only. Whether `Claim` says what the theorem above says is a judgement made by reading [`Statement.lean`](Statement.lean).

## Is it new?

**Fairly sure.** Nobody was found with O(C + D), and no example that would have refuted it.

**The nearest work is two days old and shares the main idea.** Jiaxuan Ma, Mengyuan Hu, Yong Chen, Guohui Lin and An Zhang ([arXiv:2612.46012](https://arxiv.org/abs/2612.46012), 29 December 2026, for flow shops; a [newer manuscript](https://github.com/jiaxuanma0311-prog/shop-scheduling-lean) of 30 December for all acyclic job shops) study schedules *without* interruptions. They prove O(max(C, D) · log m) for m machines and show that, unless P = NP, no polynomial-time algorithm guarantees better. They too shift blocks of operations, one time scale after another, by vector balancing. The two proofs were found independently. They do not treat interruptions, where the logarithm disappears.

**An old remark.** Goldberg, Paterson, Srinivasan and Sweedyk (SODA 1997, page 3 of the [authors' version](https://www.cs.ox.ac.uk/people/leslieann.goldberg/papers/scheduling.pdf)) say in passing that the result of Leighton, Maggs and Rao gives this theorem. They give no proof, and it does not follow directly: when an operation is cut into single steps, its job uses the same machine many times, which that result does not allow. The later papers of Feige and Scheideler and of Rothvoß treat the question as open.

**What this does not answer.** Leighton, Maggs and Rao asked about job shops in which a job may come back to a machine. That wider question is not settled here.

**What was searched**, on 24, 30 and 31 December 2026: arXiv, zbMATH Open, OpenAlex, DataCite, Hexagon and GitHub, under the names of the problem (preemptive or acyclic job shop, packet or message routing, congestion and dilation, applications of the Komlós theorem), the works that cite Leighton, Maggs and Rao, Feige and Scheideler, and Rothvoß, and the public collections and registries of machine-found proofs listed in [the prior-art note](../../docs/prior-art.md).

**Earlier work, credited here.**

| Statement | Who | When |
|---|---|---|
| O(C + D) for operations of length one | F. T. Leighton, B. M. Maggs, S. B. Rao, FOCS 1988 and [Combinatorica 14](https://doi.org/10.1007/BF01215349) | 1988, 1994 |
| O(C + D · log log p) with interruptions; without them more than a constant times C + D is sometimes needed | U. Feige, C. Scheideler, STOC 1998 and [Combinatorica 22](https://doi.org/10.1007/s004930200018) | 1998, 2002 |
| The Komlós conjecture | S. Guo, E. X. Fang, J. Lu, [arXiv:2609.11189](https://arxiv.org/abs/2609.11189) | September 2026 |
| The short proof of it that is followed here, with constant 36 (the Lean version here has 101) | S. R. Karingula, S. Lovett, [arXiv:2609.20979](https://arxiv.org/abs/2609.20979) | September 2026 |
| The first Lean proof of the Komlós theorem, not used here | G. Dahia, [github.com/gdahia/komlos](https://github.com/gdahia/komlos) | 2026 |

**Not searched, or not readable:** MathSciNet; the two papers of Feige and Scheideler, whose results are quoted from Rothvoß and from Svensson and Mastrolilli; five queries to Zenodo that it refused (DataCite, which holds its records, was asked); one catalogue on GitHub that no longer exists (aadrianvv/kiwi-math-slopdrop). If you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the statement. [`Proof.lean`](Proof.lean) and the files that it imports: the proof. `Signs`, `Pull`, `Cube` and `Komlos` prove the Komlós theorem; `Tent`, `Dens`, `Vector`, `Step` and `Starts` choose the delays; `Count` cuts jobs into segments; `Greedy` makes the timetable.
- [`Checks.lean`](Checks.lean): facts about the definitions, not used by the proof.
- [`PROOF.md`](PROOF.md): the argument in words, with the names of the Lean files.
- [`result.json`](result.json): the data behind this result's entry in the catalogue.
