# Dudeney's round table problem: a solution for every number of people

This is the argument behind the Lean proof in this folder, written for a reader. The machine-checked statement is `Claim` in
[`Statement.lean`](Statement.lean). Long case checks are left to Lean; each section says in which file they are.

**Theorem.** For every $`n\ge 3`$ the same $`n`$ people can be seated at a round table on $`(n-1)(n-2)/2`$ days so that every person sits
between every two other people on exactly one day.

With that number of days this is the same as Dudeney's condition that nobody has the same two neighbours twice
([`Checks.lean`](Checks.lean)). For even $`n`$ the theorem is due to Kobayashi, Kiyasu-Zen'iti and Nakamura (1993). For odd $`n`$ it was open;
the plan below covers both. The program [`plan.py`](plan.py) follows this text: it prints the plan for any number of people and checks it.

## 1. From colourings to tables

Let $`m=2r+1`$. The points are the residues mod $`m`$ and $`\infty`$. A *round* is a cycle through all points.

* $`F`$ is the perfect matching $`\{x,-x\}`$ ($`x\ne0`$), $`\{0,\infty\}`$.
* $`U`$ is the graph of all pairs $`\{x,y\}`$ whose sum, reduced to $`0,\dots,2r`$, is odd, with $`\{\infty,x\}`$ whenever $`2x`$ is odd in that sense.
  Every point has $`r`$ neighbours in $`U`$.
* The *chain* $`A`$ is the perfect matching of the pairs with sum $`1`$, and $`\{\infty,r+1\}`$. It lies in $`U`$ and has $`r+1`$ pairs. $`F\cup A`$ is a round.

**Proposition 1** (`Reduction.lean`). Let $`U`$ be split into $`r`$ perfect matchings ("colours") $`M_1,\dots,M_r`$ such that every $`F\cup M_j`$ is a round.

1. The $`mr`$ translates $`x\mapsto x+t`$ of these rounds solve the problem for $`2r+2`$ people.
2. If also every colour contains a pair of the chain, the problem is solved for $`2r+3`$ people.

*Proof.* Take three different points in the order $`a,b,c`$, $`b\neq\infty`$. One translation turns $`\{a,b\}`$ into a pair of $`F`$, another one turns $`\{b,c\}`$ into a
pair of $`F`$. The other pair then has sum $`s`$ in one case and $`-s`$ in the other, and exactly one of $`s,-s`$ is odd. So
exactly one translate of one round contains the path. (The case $`b=\infty`$ and the ends at $`\infty`$ are similar.) This is 1.

For 2 choose in every colour $`M_j`$ one chain pair $`e_j`$. One chain pair is left over. Seat the last person $`\Lambda`$ between the two ends
of $`e_j`$ in the round $`F\cup M_j`$, and between the ends of the pair left over in the round $`F\cup A`$. This gives $`r+1`$ rounds
with $`2r+3`$ people and $`m(r+1)=(n-1)(n-2)/2`$ translates. A pair $`e_j`$ is lost in $`F\cup M_j`$, but it is in $`F\cup A`$, so the paths without
$`\Lambda`$ are as before. The differences of the chain pairs are $`1,\dots,r`$, each once, so $`\Lambda`$ sits between every two people once. The
neighbour of $`\Lambda`$ on each side is followed by its partner in $`F`$, and the ends of the chain pairs are all points, each once; so
the paths $`(\Lambda,a,b)`$ come once each as well. ∎

Turning a few starting rounds, and adding a last person inside suitable pairs, is the method of Kobayashi and her co-authors. They take
the colours $`x\mapsto s-x`$ or similar rigid ones, which needs conditions on $`m`$. What is used here is that any splitting of $`U`$ will do.

## 2. Splittings from a circular order

Write $`x^+`$ and $`x^-`$ for the points $`x`$ and $`-x`$, $`1\le x\le r`$. Between two numbers $`x<y`$ the graph $`U`$ has exactly two edges, one at $`x^+`$ and one at
$`x^-`$; the sign at $`y`$ is $`+`$ exactly when $`y-x`$ is odd. The points $`0`$ and $`\infty`$ are each joined to one point of every number.

Put $`1,\dots,r`$ on a circle, $`x`$ at place $`p_x\in\mathbb Z/r`$. Call one of the two edges between $`x`$ and $`y`$ type 0 and the other type 1, and give the edge of
type $`t`$ the colour $`p_x+p_y-t`$. In the same way one of the edges from $`y`$ to $`0`$ and $`\infty`$ gets the colour $`2p_y`$ and the other $`2p_y-1`$.

**Proposition 2** (`Scheme.lean`). Suppose that for all $`x,y`$, and $`y'`$ at the place after $`y`$, the type 0 edge from $`x`$ to $`y`$ and the type 1 edge from $`x`$ to $`y'`$
start at different signs of $`x`$, and that the colours at $`0`$ and at $`\infty`$ are all different. Then this splits $`U`$ into $`r`$ perfect
matchings, and each of them gives a round with $`F`$.

*Why.* In colour $`c`$, $`x`$ is joined to the numbers at the places $`c-p_x`$ (type 0) and $`c+1-p_x`$ (type 1), by the condition once at $`x^+`$ and once at $`x^-`$. So
the round visits the places in a zigzag $`q,\,c-q,\,q+1,\,c-q-1,\dots`$, which reaches all of them. ∎

Orders with this property:

* **$`r=2h+1`$** (`OddOrder.lean`). For any permutation $`u`$ of $`1,\dots,h`$ put $`2j-1`$ at place $`2u_j-1`$, $`2j`$ at place $`2u_j`$, and $`r`$ at place $`0`$.
* **$`r=2h`$, $`h`$ odd** (`TwoOrder.lean`). The same with blocks $`\{2j-1,2j\}`$ and $`u_1=0`$.
* **$`r=8m+4`$** (`Four.lean`). $`1\;2\;|\;3\;6\;5\;4\;|\;7\;10\;9\;8\;|\cdots|\;r-1\;r`$.
* **$`r=8q`$** (`Eight.lean`). Groups $`y,y+3,y+2,y+1`$ for $`y=1,5,\dots`$, in the middle one longer group $`y,y+3,y+2,y+5,y+4,y+1`$ with $`y=4q-3`$, groups of four again, and $`r-1,r`$ at the end.

With part 1 of Proposition 1 this solves the problem for all even $`n`$, apart from $`6, 10, 18`$, which are done by a list.

## 3. One exchange

For odd $`n`$ every colour must contain a chain pair. There are $`r+1`$ chain pairs and $`r`$ colours, but in the orders above some
colour $`Q`$ has none. The orders are chosen so that $`Q`$ is the only one, and some colour $`P`$ has at least two.

**Proposition 3** (`Split.repair` in `Reduction.lean`). Let $`W`$ be a set of points that is a union of cycles of $`P\cup Q`$ and contains some but not all of the chain pairs of $`P`$. Exchange $`P`$ and
$`Q`$ inside $`W`$. If both new colours still give rounds with $`F`$, the problem is solved for $`2r+3`$ people.

*Proof.* The new colours are perfect matchings of the same edges, and now each contains a chain pair. ∎

So all that is left is to find orders for which the two new colours give rounds.

## 4. Counting to three ($`r=2h+1`$, that is $`n=4h+5`$)

Here $`P`$ and $`Q`$ are the colours 1 and 3 (`OddSwap.lean`, `OddGood.lean`, `OddDone.lean`). Let $`v_b`$ be the $`j`$ with $`u_j=b`$, and $`v_{h+1}=h+1`$. The two colours join the blocks
along the path

```math
1,\;h+1,\;2,\;h,\;3,\;h-1,\dots
```

Give every block on it a height $`H`$: one step up when $`v`$ goes up, one step down when $`v`$ goes down. Label the points $`(2j-1)^+,(2j-1)^-,(2j)^+`$ of a
block with $`0,1,2`$. Then the edges of $`P\cup Q`$ between neighbouring blocks keep (label − height) mod 3, apart from the points $`(2j)^-`$,
which stay among themselves. So $`P\cup Q`$ runs in three strands that wind around each other, and $`W`$ is made of the strand (label − height) ≡ 1, the points $`(2j)^-`$, $`0`$ and $`\infty`$.

Whether the new colours are rounds can be read off by walking along the path from both ends and counting mod 3 the blocks where the strand of $`W`$ does not pass
through $`(2j)^+`$: a counter with three states, which must never close up early and must not end in the wrong state. Together with
"the sums $`u_j+u_{j+1}`$ take the values that make every other colour contain a chain pair", this is a list of conditions on the order $`u`$ alone (`Ord.Good`).

Good orders, as runs of the blocks $`u_1,u_2,\dots,u_h`$ ($`a..b`$ up or down in steps of 1, or of 2 where marked ′), for all $`t\ge0`$:

| $`h`$ | order |
|---|---|
| $`4t+7`$ | $`(2t+5..4t+7)'\,(1..2t+4)\,(2t+6..4t+6)'`$ |
| $`8t+18`$ | $`4t+10\;(2..2t+4)'\;6t+14\;(2t+7..4t+9)'\,(1..2t+5)'\,(6t+15..8t+18)\,(4t+11..6t+13)\,(2t+6..4t+8)'`$ |

and eleven more in the files `Odd02.lean` to `Odd13.lean` (the first lines of each file give the order). The classes of $`h`$ that they cover are $`4t+7`$, $`8t+18`$, $`8t+29`$ and $`8t+16`$ (two of three $`t`$ each),
$`16t+33`$, $`16t+36`$, $`16t+38`$, $`16t+41`$, $`16t+44`$, $`16t+46`$ (two of three $`t`$), $`24t+16`$, $`24t+38`$, $`24t+45`$. Fourteen single
orders (`OddSmall.lean`) fill the gaps, and together this is every $`h\ge7`$ and $`h=3`$.

## 5. The same for $`r=2h`$, $`h`$ odd ($`n=4h+3`$)

The colours are $`P=-2`$ and $`Q=0`$ and the picture is the same with other ends (`TwoSwap.lean`, `TwoGood.lean`, `TwoDone.lean`). Three orders are enough for $`h\ge5`$: the natural one,
$`u_j=j-1`$, when 3 does not divide $`h`$, and one each for $`h=12t+15`$ and $`h=12t+9`$ (`Two01.lean`, `Two02.lean`).

## 6. $`r`$ divisible by 4 ($`n=16m+11`$ and $`n=16q+3`$)

Here the order is fixed and the two new rounds are written down (`AnyOrder.lean`, `AnySwap.lean`, then `Four*.lean` and `Eight*.lean`). For $`r=8m+4`$: $`Q=0`$, $`P=r-4`$, and $`W`$ consists of $`x^+`$ with
$`x\equiv3`$ (mod 4), $`x<r/2`$, or $`x\equiv2`$, $`x>r/2`$, or $`x=r`$, and of $`x^-`$ with $`x\equiv3`$ (mod 4). The new round of $`P`$ goes through the numbers

```math
0,\;r-1,3,r,r-4,1,r-3,2,\;\dots\;\big|\;r+2-4j,\,4j+3,\,r-1-4j,\,4j+2,\,r-4-4j,\,4j+1,\,r-3-4j,\,4j\;\big|\;\dots,\;4m+6,4m+3,4m+2,4m,4m+1,\;\infty
```

with $`j=1,\dots,m-1`$, which meets every number once; the new round of $`Q`$ has the same shape. For $`r=8q`$: $`Q=r-6`$, $`P=r-4`$, with two similar lists (`EightRound.lean`).

## 7. Small numbers

The families leave out the odd numbers $`3,5,7,9,11,13,15,19,21,25,29`$ and the even numbers $`6,10,18`$. For $`6, 7, 9`$ there is a list of seatings (`Raw.lean`), for the others a list of $`r`$ matchings as
in Proposition 1 (`Small.lean`). Lean checks the lists directly. `Proof.lean` puts everything together. ∎
