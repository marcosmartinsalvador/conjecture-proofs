# The number of steps grows: the argument in words

The whole claim is in Lean (`Proof.lean`, theorem `result`). This page only helps a reader.

**Theorem.** For every b there is N₀ such that for all N ≥ N₀, every leader election for N processes from read/write registers (any number of registers,
any size, any coins) has a strong adaptive adversary against which the expected value of the largest number of steps taken by one process is at least b.

**Set-up.** Suppose not, for some b. Then there are such methods for more and more processes, and with a = 2b, whatever the adversary does, the probability
that somebody takes a steps is at most 1/2. Call an event *positive* if its probability stays above a constant along (an ultrafilter on) this sequence.

**Groups.** A group is a small set of processes, with random names, that has only read what its own members wrote, or what nobody has written. So it runs as
if nobody else existed. Two independent copies of a group do not notice each other as long as
- registers that a copy writes at random places are rare: no single register is hit with a probability that stays above a constant;
- a register that is hit with positive probability (*heavy*) is written only when the copy first *covers* it: some member of the copy is about to write there,
  and does so before the copy goes on. That hides whatever other copies left there.

Two consequences.
1. *Nobody is old.* If a member had a steps on a positive event, then among many copies one would have it with probability above 1/2.
   (Lean: `Fine.not_old`. No adversary is written down there: letting a process move can only lower the best adversary's chance if the choice looks at coins not yet tossed,
   so the expected value of the best chance never goes up, `Samp.fair_step`.)
2. *Somebody is stuck.* If on a positive event every member of a group has its answer, one copy alone has a leader, and two copies have two. Contradiction
   (`Fine.not_all_done`).

**Stages.** A stage has a group whose members are all about to write, and together cover a set S. In a *block* every member takes that step, and then the members run one after
the other, oldest first, each until it has its answer or is about to write into a heavy register outside S (*stuck*). By 2, somebody gets stuck. The next group is an unused copy
of the group together with the stuck members of a used copy; S grows by the registers they are about to write (`Thru.next`).

**Why this must end.** Write down the block of a stage as a list of marks: `inn` (uses S), `out` (uses another register), `stop`, `fin`. The unused copy comes first in the next
stage, so its list is the same up to the first place where it touches one of the new registers; there an `out` or a `stop` turns into an `inn` (`Thru.copy`). A place can be the first
change only finitely often once the earlier places are quiet, so the first change moves to infinity, and each member is stuck only finitely often. Each new member comes from a stuck
one and has at least one step more. So for every e all but finitely many members have at least e steps. With e = a this contradicts 1 (`no_endless_stages`).

**What it does not give.** No rate: how fast the bound grows is not computed. Whether the tournament's O(log N) is best possible stays open. The bound is for the expected value of the largest number of steps,
not for the largest expected number of one process, which can be smaller. And it is for the strong adversary: it says nothing about one that fixes the order beforehand.
