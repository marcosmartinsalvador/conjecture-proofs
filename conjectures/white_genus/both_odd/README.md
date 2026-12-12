# The case of two odd smaller parts, written out separately

This folder holds the first version of [this result's page](../README.md), as it stood on
12 December 2026 before the proof of the whole conjecture was reviewed: a self-contained
proof that for all l ≥ m ≥ n ≥ 3 with m and n odd the orientable genus of $`K_{l,m,n}`$ is
⌈(l − 2)(m + n − 2)/4⌉.

It is the same mathematics as sections 2 to 6 of [`../PROOF.md`](../PROOF.md), found by
OpenAI's GPT-6.3 Astra. The text here was written from scratch with Claude after the
review of that part, with every step spelled out, and the programs were written from this
text, not taken from Astra's. So it serves as a second, independent account of one case
of the theorem.

| File | What it is |
|---|---|
| [`PROOF.md`](PROOF.md) | The written proof of the case m, n odd, n ≥ 3, with the three statements it takes from the literature listed in its section 9 |
| [`scripts/construct.py`](scripts/construct.py) | Builds the embedding described in `PROOF.md` |
| [`scripts/check.py`](scripts/check.py) | Verifies an embedding; shares no code with `construct.py` |
| [`scripts/run_tests.py`](scripts/run_tests.py) | Tests the lemmas of `PROOF.md` and the final genus over a range of sizes |
| [`scripts/small_cases.json`](scripts/small_cases.json) | Six small embeddings used as data, found by GPT-6.3 Astra |
| [`scripts/output/`](scripts/output/) | Saved output of two test runs: every pair of odd numbers 3 ≤ n ≤ m ≤ 51 with l = m, …, m + 5 (910,884 checks), and up to m = 75 (3,966,799 checks); none failed |
| [`scripts/README.md`](scripts/README.md) | What each program does and how to run it |

Where this text says that White's conjecture stays open, or that nothing is known for an
even m or n, it describes the state before the full proof; the page above is the current
one.
