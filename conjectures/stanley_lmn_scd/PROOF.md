# The proof that is checked in Lean, for a reader

**Theorem.** For every m ≥ 5 there is n₀ such that, for all n ≥ n₀, L(m,n) has a symmetric chain decomposition.

This is a partial answer to a question of Stanley (1980), who asked it for all m and n. That question stays open. The proof gives no
value for n₀. For m ≤ 6 the answer was already known for every n (Wen for m = 5 and 6, the case 6 as a computer-assisted preprint), so
the new cases start at m = 7.

This text follows the Lean files and names the theorem that proves each step. The Lean proof is complete; here the
routine estimates are left out. "Constant" means a number that depends only on m, and c, C stand for positive
constants that may change from line to line.

## 0. Notation

An element of L(m,n) is a tuple y = (y₁ ≤ ... ≤ y_m) with 0 ≤ y₁ and y_m ≤ n. The numbers yₐ are its *rows*, y_m is the *top
row* and n is the *ceiling*. L_i is the set of elements with sum i and p_i is its size. An element of L_{i+1} covers an element of L_i when it
is obtained by adding 1 to one row. For A ⊆ L_i let N⁺(A) ⊆ L_{i+1} be the set of the elements that cover an element of A, and for F ⊆ L_{i+1}
let N⁻(F) ⊆ L_i be the set of the elements covered by an element of F. The map c(y) = (n − y_m, ..., n − y₁) turns the order around.

In Lean, `srt n m i` is L_i, `p n m i` is p_i, `upS` and `loS` are N⁺ and N⁻, `cube v q k` is the set of all tuples in {0,...,v}^q with
sum k, in any order, and `Q v q k` is its size. From section 5 on, m is written `f + 3`.

## 1. Working from the middle outwards

A *state* at level i ≤ mn/2 is a permutation π of L_i such that the levels i, ..., mn − i can be split into symmetric chains
in which the chain that starts at x ends at c(π(x)) (`State` in [`States.lean`](States.lean), `St` in [`StF.lean`](StF.lean)). So a state at level 0 is
a symmetric chain decomposition.

- **Start.** If mn is even, the identity is a state at the middle level (`state_even`). If mn is odd, one needs a perfect matching between the two middle
  levels (`state_odd`).
- **No set shrinks below the middle.** For i < mn/2 and A ⊆ L_i, |A| ≤ |N⁺(A)| (`peck` in [`Peck.lean`](Peck.lean)). This is due to Stanley and is proved here with the
  raising and lowering operators of the box. With Hall's theorem it gives the perfect matching just mentioned.
- **One step.** Let π be a state at level i+1. A state at level i is the same as two matchings of L_i into L_{i+1} along covers, one for the lower ends of the chains and
  one for the upper ends, which use the same chains (`state_step`). By Hall's theorem such a pair exists if
  > (SP) |A| + |F| ≤ |N⁺(A)| + |N⁻(F)| for all A ⊆ L_i and F ⊆ L_{i+1} with |F| ≤ |N⁺(A)|

  (`hall_step_of_sp` in [`Hall.lean`](Hall.lean), `st_sp`).
- **The two halves fit together.** If the *identity* is a state at some level i, then the remaining levels are easy: match each level below into the next one, by `peck`,
  and use the mirror image above (`state_descend`, `scd_of_st`).

So two things are needed. First, (SP) at all levels from the middle down to a constant level (sections 2 to 4). Second, a way to arrive
at the identity and not at some unknown permutation (sections 5 to 7).

## 2. Sets of medium size grow fast enough

**In the cube.** Let S be a set in level k of {0,...,v}^q that is neither less than a fraction η of the level nor more than 1 − η of it. Then

> |N⁺(S)| / Q_{k+1} ≥ |S| / Q_k + c/v

for k in the middle range (`gain` in [`CubeGain.lean`](CubeGain.lean)). The proof is by induction on q. Cut S into slices by the first coordinate, and let d_j be the
density of slice j. The upper neighbours in a slice come from the same slice and from the one before, so their density is at least the maximum of two neighbouring d_j. The exact weights (`gain_identity`
in [`CubeNmp.lean`](CubeNmp.lean), bounds in [`CubeAlBe.lean`](CubeAlBe.lean)) show that a set with a small gain has almost constant d_j. By induction almost all d_j are close to 0 or to 1. So all of them are
close to 0, or all are close to 1, which is excluded. The bounds on the weights use a strict form of the log-concavity of the numbers Q_k
([`QBasic.lean`](QBasic.lean), [`QMid.lean`](QMid.lean), [`QStrict.lean`](QStrict.lean)).

**For increasing tuples.** Apply this to the set S of all rearrangements of the members of A ⊆ L_i, and count orbits with Burnside's lemma (`burnside` in [`Sorted.lean`](Sorted.lean)). The identity permutation
contributes the gain, of order n^{m−2}; all other permutations together contribute errors of order n^{m−3} ([`Fixed.lean`](Fixed.lean)). The result is `gainS` in [`SortedGain.lean`](SortedGain.lean): for sets of medium size

> |N⁺(A)| ≥ (Q_{i+1}/Q_i)·|A| + c·n^{m−2}.

## 3. Small sets grow fast enough

This is the heart of the matter. The inequality |N⁺(A)|/p_{i+1} ≥ |A|/p_i, which would make everything easy, is *false* in L(m,n): it fails for single elements that are covered by one element only, such as
a tuple of m equal rows. The proof shows that, up to a constant, such elements are the only obstruction.

**No ceiling.** Let k < v, so that every row can be raised as far as needed. Let each y ∈ A send out a total of 1 to the elements that cover it: at least c to each of them, most of it to the one in which the top row is raised, with a
small correction. Then no element receives more than 1, except the one that covers a tuple of equal rows ([`Cover.lean`](Cover.lean), [`Flow.lean`](Flow.lean)). Hence (`flow_bound`)

> |N⁺(A)| ≥ |A| + c·Per(A) − c·[A contains a tuple of equal rows],

where Per(A) is the number of pairs y' < x with x ∈ N⁺(A) and y' ∉ A. An isoperimetric inequality, proved by moving boxes between rows along fixed paths, bounds |A| by a multiple of R·Per(A) as soon as
|A| ≤ c·R^{m−1} and R ≤ c·k (`iso` in [`Iso.lean`](Iso.lean)). So small sets grow by much more than is needed (`small_gain` in [`Box.lean`](Box.lean)). Also, for q ≥ 3 rows, |N⁺(A)| ≤ |A| happens only if A consists of a tuple
of equal rows (`tight` in [`Tight.lean`](Tight.lean)).

**With the ceiling.** Now the number q of rows is reduced one at a time. The statement proved by induction on q (`SI` in [`Recur.lean`](Recur.lean)) says: a set A of tuples with q rows, just below the ceiling n, grows faster than the whole of L(m,n) does, by a margin
ρ/n per element, *unless* every member of A has the form (b, ..., b, n, ..., n) with at least three equal rows b. For the step, choose a threshold t slightly below n.

- *The part of A with top row below t.* Either it is large, and then section 2 applies in the box with ceiling t − 1, whose level sizes grow faster than those of L(m,n) ([`Ratio.lean`](Ratio.lean), [`BoxLarge.lean`](BoxLarge.lean)). Or the threshold can be chosen
  so that few elements touch it (`threshold` in [`Box.lean`](Box.lean)), and then the bound without ceiling applies ([`BoxGain.lean`](BoxGain.lean)).
- *The slices with top row t, t+1, ..., n.* Each is a set of tuples with q − 1 rows and is covered by the induction ([`Slice.lean`](Slice.lean)). If a slice is one of the exceptions (b, ..., b, n', ..., n') for its own ceiling n' < n,
  then raising its top row gives an element that is not yet counted, or the next slice is not exceptional and pays for both ([`Step.lean`](Step.lean)).

Near the top levels the whole of L(m,n) shrinks and a simpler version of the same recursion is enough (`SII` in [`RecurTop.lean`](RecurTop.lean), [`TopGG.lean`](TopGG.lean)). At q = m the
result is `small_sets` in [`SmallSets.lean`](SmallSets.lean): for |A| ≤ δ·n^{m−1}, n|N⁺(A)| ≥ n(Q_{i+1}/Q_i)|A| + ρ|A| − C.

## 4. Every level can be reached

Sections 2 and 3 together give |N⁺(A)| ≥ (p_{i+1}/p_i)|A| − C/n unless A is almost the whole level ([`Upper.lean`](Upper.lean)). Applying this on the mirror image, and to a part of F if F is large, one gets for *all* F ⊆ L_{i+1} (`lo_all` in [`Lower.lean`](Lower.lean))

> |N⁻(F)| ≥ (p_i/p_{i+1})|F| − C/n.

The error C/n is less than one, and the sizes of sets are integers. This gives (SP) for every level between a constant i₀ and the middle (`sp_up` in [`SPUp.lean`](SPUp.lean)). For i ≤ n the ceiling plays no part, so L_i is
the same as in L(m,i), and one uses the result for n = i. Hence there is a state at every level i ≥ i₀ (`st_exists`).

## 5. Tokens: many states at once

From here on i ≤ n, so there is no ceiling, and an element is determined by its first m − 1 rows, the *short rows*. A finite set of chains is marked with *tokens*. One looks for states in which the tokens sit at prescribed places at the lower ends and
at prescribed places at the upper ends, and are matched by any permutation σ from a set Σ, while all other chains are the same for every σ ∈ Σ (`Fl` in [`Fl.lean`](Fl.lean), `Fc` in [`Cfg.lean`](Cfg.lean)).

**Steps with tokens.** A step may prescribe where the tokens go if (SP) still holds after these places are removed. For large sets this follows from sections 2 and 4, if the prescribed places have a small surface (`asm` in [`Asm.lean`](Asm.lean)). For a bounded number of tokens at a high level it is enough to look
at sets of bounded size (`bdd` in [`Bdd.lean`](Bdd.lean)). For those there is a direct count: let all tokens but one *rest*, which means that they only lower their top row. Adding 1 to the top row is one-to-one, so at most one element is lost at the place of the active token, and the end of a line
through that place gives one element back (`core`, `leg_up`, `leg_dn` in [`Leg.lean`](Leg.lean), `legs` in [`Legs.lean`](Legs.lean)). The outcome is that one token at a time can be moved to a free place in good position, while the others wait (`fc_step`).

**Any places can be prescribed** (`insert_all` in [`Insert.lean`](Insert.lean)). By induction on the number of tokens: take a chain with both ends far from all walls, which exists by counting ([`Deep.lean`](Deep.lean)), and bring its two ends down to the wanted places, row by row ([`Ins.lean`](Ins.lean)).
Here Σ contains only the identity.

**All even permutations** (`alt_all` in [`Gate.lean`](Gate.lean)). Put three tokens at z + e₁, z + e₂ and z + e₁ + e₂, where e₁, e₂ add 1 to the first or the second row. In one step they can go down to z + e₁, z and z + e₂, or to z, z + e₂ and z + e₁. As sets, the places before and after are the same in both cases. The two
results differ by a 3-cycle. So Σ may be enlarged by this 3-cycle. Since the three tokens can be chosen freely, and all tokens can be brought back to any places afterwards ([`Prog.lean`](Prog.lean)), Σ contains all 3-cycles and what they generate, the alternating group.

## 6. A positive part of a level becomes flexible

Let T be the set of all short rows (y₁ ≤ ... ≤ y_{m−1}) with y₁ + ... + y_{m−1} + y_{m−1} ≤ a. These are the places that exist already at level a, and there are p_a of them (`Tl`, `card_Tl` in [`Rest.lean`](Rest.lean)).

- **Filling T.** Take p_a tokens with all even permutations, and let them enter T one by one, in an order in which smaller places come first (`corner` in [`Corner.lean`](Corner.lean), [`Fill.lean`](Fill.lean)). At such a step one element more may be lost among the lower neighbours of F. This is balanced by a gain of at least 1
  among the upper neighbours of A, at all levels not divisible by m ([`ModeOne.lean`](ModeOne.lean)). This happens at a level that may be extremely high compared with a. That is why n₀ is not explicit.
- **Resting.** Now all tokens rest, and the level goes down until i is only a constant times a (`corner_rest` in [`RestTwo.lean`](RestTwo.lean)). Here the number of tokens is no longer bounded, but an element outside T never gets into T by raising a row, and the surface of T is small.

So at level i there is a state in which a set T with |T| ≥ τ·p_i is *flexible*: with τ > 0 a constant, every even permutation of T gives another state.

## 7. The flexible set grows until it is everything

Let U be the rest of the level. A step can be arranged so that κ of the chains in U end, that at least two of the flexible chains end as well, and that no chain in U changes its partner ([`Hub.lean`](Hub.lean)). Then the
new U is smaller by κ. The new flexible part takes *every* permutation, because an odd permutation can be repaired with the two flexible chains that ended (`flex_lift`, `grow_step` in [`Grow.lean`](Grow.lean)). By sections 2 to 4 the following values of κ are allowed at level i:

1. while |U| ≥ δ·p_i: κ ≈ (1 − p_{i−1}/p_i + c/i)|U|, so the proportion |U|/p_i falls like a power of i (`rate1` in [`RateA.lean`](RateA.lean));
2. while C·i ≤ |U| ≤ δ·p_i: κ ≈ (K/i)|U| for any prescribed K, so |U| falls faster than any prescribed power of i (`rate2` in [`RateB.lean`](RateB.lean));
3. when |U| ≤ c·i: κ = 1, whenever the new level is not divisible by m (`rate3`).

Hence U becomes empty while the level is still as high as we like (`evol1`, `evol2`, `evol3`, `grow_all` in [`Evol.lean`](Evol.lean)). Then every permutation is a state, the identity too, and section 1 finishes the proof (`result` in [`Proof.lean`](Proof.lean)).

**Order of the choices.** First the constants above, then the level i at which section 7 starts, then a, then the level at which T is filled, and n₀ last.
