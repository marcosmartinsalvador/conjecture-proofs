# The Boyer-Moore automaton can have exponentially many states: the argument in words

The whole theorem is checked in Lean ([`Proof.lean`](Proof.lean): `lower`, and `result` for the claim). This page tells the same proof in words.

**Theorem.** For every m ≥ 25 there is a pattern of length m over two letters whose automaton has at least 2^(⌊(m-25)/16⌋+1) states. (No pattern has more than 2^m.)

**The object.** The pattern lies over a window of the text, and a state is the set of window places whose letter is known; the known letters agree with the pattern. Always the rightmost unknown place is read.
A letter that fits becomes known. Otherwise, or when all is matched, the pattern moves right by the least amount that contradicts nothing known.

**Idea.** Think of the ends of the window as moving over the text. A known letter `a` at place r forbids every window end e for which the pattern has `b` at distance e - r from its right end.
So the search writes `a`s on the text at the ends it visits, and each `a` forbids some later ends: old marks decide where new marks are written. We choose the pattern so that
a row of k+1 marks (there or not) is copied, moved by one slot and negated, and one new bit comes in that the text chooses. Then every word of k+1 bits can be written.

**The pattern.** Take k ≥ 0, T ≥ 16k+17 and m = T+8. Count distances from the right end (0 is the last letter). The pattern has `b` at the distances

  0, 1, 3, 4, 5, 6; 11+8j, 12+8j, 13+8j for 0 ≤ j < k; 12+8k, 13+8k; T, T+1, T+3,

and `a` elsewhere.

**One round.** Put the window end at 0. Suppose the known letters are only `a`s: slot j is the place at distance T-3-8j, and x_j says whether it is known, for 0 ≤ j ≤ k. (Two more places, at distance T+4 and T+5,
may be known; they play no part.) The text now goes on in one of two ways.

*Type 1:* `b`, `b`, `b` are read at 0, -1, -2, and the last one does not fit. A window end 0 < e ≤ T+7 must now have `b` at the distances e, e+1, e+2 (those inside the window). That leaves e = 4 and e = 3+8i, 0 ≤ i ≤ k.
End 3+8i is forbidden exactly if x_i = 1 (distance T). End 4 is always forbidden: by the `a` at 3 if that was visited (distance 1), by slot 0 if not (distance T+1). At every end that is visited `a` is read. The next
visited end after these is T+8; there the three `b`s are out of the window and the known places are the `a`s at 3+8i with x_i = 0. That is the same kind of state, with x'_j = 1 - x_{j+1} for j < k and x'_k = 0.

*Type 2:* `b`, `b`, `a`, `a` are read at 0, -1, -2, -3, and the last one does not fit. Now the ends left are 5, 12+8j for j < k, and 12+8k. End 12+8j is forbidden exactly if x_{j+1} = 1 (distance T+1); 5 and 12+8k are always visited.
End T+8 is forbidden by the `a` at 5 (distance T+3). At end T+9 the state has x'_j = 1 - x_{j+1} for j < k and x'_k = 1.

That no other known letter forbids any of these ends is a short check of distances (in Lean: `ok_one`, `ok_two`, by `omega`).

**Count.** Start with nothing known (x = 0). By induction on n, after n rounds the last n bits can be made anything: to get z, first prepare the bits 1 - z_{j-1}, then use a round of type 1 or 2 according to z_k.
So for each of the 2^(k+1) words x there is a state with these slots, and they are different sets. With k = ⌊(m-25)/16⌋ this is the theorem.
