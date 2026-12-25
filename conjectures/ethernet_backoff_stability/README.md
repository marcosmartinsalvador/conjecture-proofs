# Ethernet's waiting rule is stable at load 1/(200 ln(n + 1))

**Theorem.** Let n ≥ 1 stations, each with a queue, share one channel under binary exponential backoff, and let each station get a new message with probability λ/n in every step. If 0 ≤ λ ≤ 1/(200 ln(n + 1)), the system is stable: starting empty, the mean time until all queues are empty again is finite.

**Checked in Lean, in full.** This is a partial answer to a question of Al-Ammal, Goldberg and MacKenzie (2001): is the system stable at some constant rate λ, the same for every n? That stays open. Before, stability was known for large n up to a rate of about n^(−0.75), and the authors named improving this bound as a natural open problem. The proof and the Lean version were made with Claude.

**Read:** [written proof](PROOF.md) · [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

**How to cite.** Marcos Martín Salvador, "Ethernet's waiting rule is stable at load 1/(200 ln(n + 1))", conjecture-proofs, 25 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/ethernet_backoff_stability>.

| | |
|---|---|
| Kind | Partial result: stability up to a rate of order 1/log n, where the question asks for a constant rate |
| Outcome | Stable up to order 1/log n, up from n^(−0.75) |
| Source | [H. Al-Ammal, L. A. Goldberg, P. MacKenzie, "An improved stability bound for binary exponential backoff"](https://www.cs.ox.ac.uk/people/leslieann.goldberg/papers/backoff.pdf), Theory of Computing Systems 34 (2001), Section 1 |
| Machine check | **Yes.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem above, with no assumption; about 800 lines of Lean in 7 files. See [machine check](#machine-check) |
| Review | The Lean statement was compared with the source, line by line, by a separate session that wrote neither the statement nor the proof (25 December 2026) |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

On the first Ethernet networks many computers shared one cable. If two of them sent at the same time, both messages were lost and had to be sent again. The rule that decides how long to wait is *binary exponential backoff*: after b collisions a message is sent in each step only with probability 2^(−b), so every collision halves the chance.

Does this rule keep up with the traffic? Let λ be the average number of new messages per step, over all n computers together. The system is called *stable* if it keeps coming back to the state in which nothing waits, after a finite time on average. For large n it is unstable when λ is above 1/2 (Håstad, Leighton and Rogoff). Goodman, Greenberg, Madras and March showed in 1988 that it is stable when λ is below n^(−c log n), for some constant c, and Al-Ammal, Goldberg and MacKenzie raised this in 2001 to about n^(−0.75). Both bounds shrink quickly as computers are added. The bound on this page is of order 1/log n, so it shrinks only very slowly.

The comparison is for large n: with the constant 200 of this page, 1/(200 ln(n + 1)) is larger than n^(−0.75) from about n = 25,000 on. The constant was not optimised.

**What is not proved.** Stability at one constant rate for every n, which is the main question of the 2001 paper. The potential used here can't settle it alone: it pays for collisions with a sum of the waiting levels, of which there are about log n.

## The statement as printed

Al-Ammal, Goldberg and MacKenzie, in the authors' version of 24 February 2000, page 3, after their bound of about n^(−.75):

> thus a natural open problem is to improve this bound. Perhaps the most interesting (and difficult) question raised by this work is whether an n-user system is stable for some constant arrival rate.

The theorem on this page improves the bound. It does not answer the question in the second sentence.

## What is proved

The model is that of the paper. In each step, first every station gets a new message with probability λ/n, independently, and puts it at the end of its queue. Then every station with a message sends the first one with probability 2^(−b), independently, where b counts the collisions of that message; so a message that reaches the head of its queue is sent at once the first time. If exactly one station sends, its message leaves. If two or more send, no message leaves, and each of the messages sent has one more collision.

`Claim` ([`Statement.lean`](Statement.lean)) says: for every n ≥ 1 and every real λ with 0 ≤ λ ≤ 1/(200 ln(n + 1)), the system is `Stable`. Here `noReturn p t x` is the probability that the system, started in state x, is not empty after any of the steps 1 to t, and `Stable` says that the sum of these probabilities over all t, for the empty start, is finite. That sum is the mean time of the first return to the empty state, so this is the definition of the paper (positive recurrence).

[`Sanity.lean`](Sanity.lean) proves small facts about the definitions: the probabilities of all sets of senders add up to 1, `noReturn` lies between 0 and 1, two stations that send together both count a collision, a station that sends alone loses one message, and a single station sends each message in the step in which it arrives.

## Idea of the proof

Look for a quantity W ≥ 0 that falls on average in every step, whatever the state. Then the return time is finite, by a classical argument of Foster.

The natural start is the sum of 2^b over the stations with a message. A station sends with probability 2^(−b), and a success then removes 2^b, so each waiting station gives a gain of 1 per step on average. But a collision doubles 2^b, so if E|S| is the mean number of senders and A the number of stations with a message, collisions cost up to 2A·E|S|. This can be much more than the gain of A.

The new part is a second term that pays for this exactly. Let U be the sum of min(b, k) over the stations with a message, with 2^k about 8n. In a collision each sender adds 1 to U, except those with b ≥ k, which almost never send. So the term −2A·U falls by 2A for each sender, in every state. A successful message can take up to k away from U, and this has to be paid for by the message that leaves. The terms (2k + 1)(A² + A) and 2n(k + 1) + 1 for each further message in a queue do that, and they also keep W from being negative.

The cost comes with the arrivals: each new message raises W by an amount of order kA, or of order nk if its station is waiting already, which has a probability of only λA/n. So the arrivals cost of order λkA per step, less than the gain of order A as long as λ is below a constant over k, and k is about log₂ n. The [written proof](PROOF.md) is about two pages.

## Machine check

The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on 25 December 2026
(`tools/check_lean.sh ethernet_backoff_stability --trusted-ref origin/main --require-sandbox`), printed:

```
ACCEPTED  slug=ethernet_backoff_stability  result : Claim  (Claim as defined in conjectures/ethernet_backoff_stability/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 5cf6606ce21d999c   proof sha256: 9c6e252d982c9f1f   files:Statement Pick Send Mean Arrive Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as origin/main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

`REVIEW.md` in the last line is a review file in the repository where the work was done. This output says that Lean's kernel accepts `result : Claim` with the three standard axioms only. Whether `Claim` says what the theorem above says is a judgement made by reading [`Statement.lean`](Statement.lean).

The key inequality was also tested with exact fractions on random states with 1 to 5 stations: [`code/potential_check.py`](code/potential_check.py).

## Is it new?

**Fairly sure.** This is the first improvement of the bound of 2001 that the searches found. In February 2026 Goldberg and Lapinskas still gave O(n^(−0.75)) as the best rate they knew of.

**What was searched**, on 24 and 25 December 2026: arXiv, zbMATH Open, OpenAlex, Zenodo, Hexagon, aiXiv and GitHub, under the names of the rule (binary exponential backoff, exponential backoff, Ethernet, contention resolution, acknowledgement-based protocols, slotted Aloha) and of the property (stability, positive recurrence, stable arrival rates); and the public collections and registries of machine-found proofs listed in [the prior-art note](../../docs/prior-art.md).

**Earlier work, credited here.**

| Statement | Who | When |
|---|---|---|
| Stable for λ < n^(−c log n), some constant c | J. Goodman, A. G. Greenberg, N. Madras, P. March, J. ACM 35 | 1988 |
| Stable for λ up to about n^(−0.75), n large; the question of a constant rate | H. Al-Ammal, L. A. Goldberg, P. MacKenzie, Theory of Computing Systems 34 | 2001 |
| Unstable for λ > 1/2, n large; other waiting rules, with polynomial backoff, are stable for every λ < 1 | J. Håstad, T. Leighton, B. Rogoff, SIAM J. Comput. 25 | 1996 |
| With infinitely many users and no queues: unstable for every λ > 0; the same for every backoff rule | D. Aldous; L. A. Goldberg, J. Lapinskas, [arXiv:2602.21315](https://arxiv.org/abs/2602.21315) | 1987; 2026 |

**Not searched, or not readable:** MathSciNet; the printed version of the 2001 paper (the authors' version was read); B.-J. Kwak, N.-O. Song and L. E. Miller, "Performance analysis of exponential backoff" (2005), whose earlier report of 2003 works with an approximation; F. Borgonovo and M. Cesana (2008), on two users; and one of five paper numbers in GitHub's code search, which did not answer. If you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the statement. [`Proof.lean`](Proof.lean), with [`Pick.lean`](Pick.lean), [`Send.lean`](Send.lean), [`Mean.lean`](Mean.lean) and [`Arrive.lean`](Arrive.lean): the proof.
- [`Sanity.lean`](Sanity.lean): small facts that test the definitions.
- [`PROOF.md`](PROOF.md): the proof for a reader.
- [`code/potential_check.py`](code/potential_check.py): an exact test of the key inequality on small systems.
- [`result.json`](result.json): the data behind this result's entry in the catalogue.
