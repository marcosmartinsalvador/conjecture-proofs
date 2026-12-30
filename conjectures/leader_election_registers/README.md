# Electing a leader from registers takes more and more steps

**Theorem.** For every b there is an N₀ such that for all N ≥ N₀, every randomized leader election for N processes that communicate through read/write registers has a strong adaptive adversary against which the expected max-step complexity, the expected value of the largest number of steps taken by one process, is at least b.

**Checked in Lean, in full.** Giakkoupis and Woelfel (2019) wrote that no super-constant lower bounds are known in this model, and Alistarh and Ellen (December 2026) still ask whether one holds. This is a partial result on the larger question of how many steps are needed: a knock-out tournament takes O(log N) (Afek, Gafni, Tromp and Vitányi, 1992), and whether that is best possible stays open. The theorem has no rate: it does not say how fast the bound grows. The proof and the Lean version were made with Claude.

**Read:** [idea of the proof](#idea-of-the-proof) · [the argument in words](PROOF.md) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

**How to cite.** Marcos Martín Salvador, "Electing a leader from registers takes more and more steps", conjecture-proofs, 30 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/leader_election_registers>.

| | |
|---|---|
| Kind | Partial result: the number of steps is not bounded by a constant; whether it grows like log N stays open |
| Outcome | Lower bound that grows with N; none was known |
| Source | [G. Giakkoupis and P. Woelfel, "Efficient randomized test-and-set implementations", Distributed Computing 2019, arXiv:1902.04002](https://arxiv.org/abs/1902.04002), Conclusion |
| Machine check | **Yes.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem above, with no assumption. See [machine check](#machine-check) |
| Review | The Lean statement was compared with the paper by a separate session that did not write it (30 December 2026) |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

Many computers share a memory in which each can only read a value or write a value. They want to agree on one of them as the leader: every computer that takes part ends with the answer "leader" or "not leader", never two are the leader, and if all that take part have ended, one of them is. The speeds are not under their control: an adversary who sees everything, all coins tossed so far included, decides who moves next.

Without coins this cannot be done with a guarantee that everybody ends. With coins it can: play a knock-out tournament, in which two computers at a time settle who goes on. That takes about log N rounds, so the unluckiest computer makes O(log N) steps on average. This is from 1992, and nobody has found anything faster against this adversary. In the other direction nothing was known: it was not excluded that some clever method needs only, say, 50 steps, however many computers there are.

This page excludes it. Whatever the method, the average number of steps of the unluckiest computer grows without bound as the number of computers grows.

**What is not proved.** That log N is the right answer, or any other rate of growth. The bound is for the expected value of the largest number of steps, not for the largest expected number of steps of one process, which can be smaller. And it is for the strong adversary: it says nothing about an adversary who fixes the order of the moves beforehand, where the 2019 paper says the question is open too.

## The statement as printed

Giakkoupis and Woelfel (2019), Conclusion:

> no super-constant lower bounds are known even in the strong adaptive adversary model

Their measure, in section 2.2, is the expected max-step complexity against an adversary: the expected value of the maximum, over the processes, of the number of shared memory steps. Alistarh and Ellen ([arXiv:2612.04240](https://arxiv.org/abs/2612.04240), 2 December 2026) call determining the expected step complexity of leader election and test-and-set from registers "one of the few major open problems in the theory of asynchronous shared memory", and say that it is not clear "whether a super-constant lower bound holds in that setting".

## What is proved

`Claim` ([`Statement.lean`](Statement.lean)) says: for every natural number b there is N₀ such that for all N ≥ N₀, for any registers (any set of them, holding values of any type, with any first contents), any countable set of coin values with any distribution, and any algorithm for N processes that is a leader election, some adversary makes the expected max-step complexity at least b.

- **Leader election.** Never two leaders, and for every nonempty set of processes: if only these take part and all of them have stopped, one of them is the leader. Nothing is asked about termination, so more algorithms are covered than in the paper.
- **The adversary** chooses the next process knowing all that has happened, earlier coins included. In Lean it is a tree that branches on every coin and stops at some point. That is no stronger than the paper's adversary, so a bound for it holds for theirs.
- **Steps.** Reading or writing a register is a step; coins are not counted. In Lean a process tosses its coin after each step and not before its first one. In the paper a coin comes first. An algorithm of the paper becomes one of the Lean kind with one useless read at the start, which changes the count by one, so the theorem for b + 1 gives the paper's version for b.
- **Test-and-set.** A test-and-set object elects a leader at no cost, so the bound holds for test-and-set from registers too.

[`Checks.lean`](Checks.lean) proves small facts about the definitions: one process alone elects itself with no step, two processes that both claim to be the leader are refused, and so on. [`TwoProcesses.lean`](TwoProcesses.lean) proves that the two-process method of Tromp and Vitányi (2002) is a leader election in this sense, with expected max-step complexity at most 20 against every adversary. So the definitions let real algorithms in.

## Idea of the proof

Suppose some constant is enough for more and more processes. Then, whatever the adversary does, the chance that a process ever takes a steps is at most 1/2, for a suitable a. Look at events whose probability does not vanish as N grows.

**Groups that seem to be alone.** A group is a small set of processes chosen at random that has read only what its own members wrote. Two copies of a group do not notice each other in a register that is hit at random places. A busy register, one that is written with a probability that does not vanish, is written only after some member that was already waiting to write there has done so; this covers whatever the other copies left. Two things follow. Nobody in a group is old, that is, has a steps: otherwise, among many copies, some process would be old with probability above 1/2. And it cannot happen that a whole group has finished: one copy alone has a leader, so two copies would have two.

**Stages.** So whenever a group runs, somebody gets stuck: it is about to write into a busy register that nobody covers yet. Now take a new copy of the group together with the stuck members of an old copy. The stuck ones cover the new registers, and the larger group can run further.

**Why this must end.** The new copy does the same as the old one up to the first place where it uses a newly covered register. Comparing the stages in this way, the first place that changes moves off to infinity, so each member gets stuck only finitely often. Each new member comes from a stuck one and has made at least one step more. So after enough stages almost all members have at least a steps, and that is excluded.

The argument uses a limit along the sequence of algorithms (an ultrafilter), which is why it gives no rate.

## Machine check

The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on 30 December 2026
(`tools/check_lean.sh leader_election_registers --trusted-ref origin/main`), printed:

```
ACCEPTED  slug=leader_election_registers  result : Claim  (Claim as defined in conjectures/leader_election_registers/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 631da6251943f847   proof sha256: 1eaba356350bd341   files:Statement Val Samp SampOps Local World World2 Prob Fam Step Term Hist Ext Next Rel Copy Family Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: 3dded3a8023e56e3 (same as origin/main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

`REVIEW.md` in the last line is a review file in the repository where the work was done. This output says that Lean's kernel accepts `result : Claim` with the three standard axioms only. Whether `Claim` says what the theorem above says is a judgement made by reading [`Statement.lean`](Statement.lean).

## Is it new?

**Fairly sure.** Nobody was found with a lower bound that grows with N for leader election or test-and-set from registers against a strong adversary, without a limit on how many processes, or values, compete for a register.

**What was searched**, on 30 December 2026, before the work, after it, and once more by the session that reviewed it: arXiv, zbMATH Open, OpenAlex, DataCite, Zenodo, Hexagon and GitHub, under the names of the problem (leader election, group election and test-and-set, with registers, shared memory, step complexity and strong adversary); every title of 2025 and 2026 that this returned; and the public collections and registries of machine-found proofs listed in [the prior-art note](../../docs/prior-art.md). The nearest pages were opened.

**Earlier work, credited here.**

| Statement | Who | When |
|---|---|---|
| Test-and-set with O(log N) expected steps against the strong adversary, by a tournament | Y. Afek, E. Gafni, J. Tromp, P. Vitányi | 1992 |
| The two-process method | J. Tromp, P. Vitányi | 2002 |
| O(log k) steps when only k processes take part | D. Alistarh, H. Attiya, S. Gilbert, A. Giurgiu, R. Guerraoui | 2010 |
| The measure used here, and the remark that no super-constant lower bound is known | G. Giakkoupis, P. Woelfel, [arXiv:1902.04002](https://arxiv.org/abs/1902.04002) | 2019 |
| An almost logarithmic lower bound when only few different values may be about to be written to the same register at any time; without that limit it gives a constant | D. Alistarh, F. Ellen, A. Fedorov, [DISC 2025](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.DISC.2025.3) | 2025 |
| Bounds on what a process does when it runs alone cannot give a growing lower bound for all algorithms | D. Alistarh, F. Ellen, [arXiv:2612.04240](https://arxiv.org/abs/2612.04240) | December 2026 |
| Lean statements on the space needed for leader election, and of the DISC 2025 bound | GitHub projects vasnesterov/formal_podc and joshlf/pnp (the second read only as search excerpts) | 2026 |

**Not searched, or not readable:** MathSciNet; DBLP, which refuses automatic reading; a few queries that Zenodo refused for their number; a list of planned statements in facebookresearch/atlas-lean, whose text could not be read. If you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the statement. [`Proof.lean`](Proof.lean) and the files that it imports: the proof.
- [`Checks.lean`](Checks.lean), [`TwoProcesses.lean`](TwoProcesses.lean): facts about the definitions, not used by the proof.
- [`PROOF.md`](PROOF.md): the argument in words, with the names of the Lean lemmas.
- [`result.json`](result.json): the data behind this result's entry in the catalogue.
