# A blind robot needs more than O(log n): the ratio (log n)^c is out of reach for every c < 2

This page says how the proof goes, with the names of the Lean files. The proof itself is the Lean version: see [the page of this result](README.md).

**Theorem** (`Statement.lean`). Randomized wall problem, the scene and the first robot are those of [`robot_wall_problem`](../robot_wall_problem/). For every c < 2 and every C there is n₀ such that for
no n >= n₀ a randomized blind robot reaches the wall at distance n in every scene with expected length at most C (log n)^c times the best route.
This holds for the robot of that page (`Reachable`), and also for every robot that knows the whole of each box it has touched and follows any path of speed at most 1 (`ReachableByAny`).

With [`robot_wall_problem`](../robot_wall_problem/) (ratio exp(C sqrt(log n loglog n)) can be reached): the best ratio is not O(log n), and it is not at least a power of n.
Between (log n)^(2-e) and exp(C sqrt(log n loglog n)) the order stays open: a power of log n is still possible.
The robot feels and does not see. The paper's "simpler case", where all boxes to the left of the robot are shown to it, is not touched, nor is a robot with eyes.

## 1. The scene (`Line`, `Boxes`)

A *strip* has height V = n. Strips are named by L bits. Level l + 1 puts two copies of level l above each other, with a gap E_l = V (2 D_l + 3) between them.
The ground is cut into columns of width 1. In the columns [2z, 2z+1] ("corridors") the strips have height V. In the columns [2z+1, 2z+2] ("places") they are wider by V on both sides. In every column
each gap is one box, and big boxes close the ground above and below. A place (z, a) of a strip can be *blocked*: one more box fills the strip there, with the widening.

- Lines between two columns are free for everybody. So a robot can change strips anywhere, at the price of the gap.
- The edges of a blocking box are free too, but they lie V below and V above the strip in the neighbouring corridors: passing a blocked place costs at least V, and at most 2V + 2 from the bottom to the bottom.
- *Why all boxes have width 1.* With one wide box for a gap, its edges are free roads along the whole gap, and a robot walks along them past everything. The first design had this mistake.

## 2. Which places are blocked (`Content`, `Law`, `Info`, `Top1`)

A copy of level 0 is one place, blocked. A copy of level l + 1 has T = 2^k slots in a row and two sides, and each pair (slot t, side s) is *on* or *off*. Off: nothing blocked. On: an independent copy of level l.
Everything below is on the circle Z/N, N = 2M. The law p_m(v) is proportional to exp(-|v|/m).

- One side is the *bad* side, by a fair coin that nobody sees.
- W is a walk on many scales, the idea of Dekel, Ding, Koren and Peres, "Bandits with switching costs: T^{2/3} regret" (arXiv 1310.2997, STOC 2014): W_0 = x_0, W_t = W_{rho(t)} + x_t, where rho(t) clears the lowest 1-bit of t, and the x_t are independent with law p_m. W' is another such walk, read from the right end.
- (t, s) throws a four-sided die: off, on, or (two faces) on exactly if zeta + W_t + W'_t + [s is bad] lies in the first half of the circle; zeta has law p_m', new for each (t, s).

So every pair is on with chance at least 1/4 whatever happens elsewhere, and the bad side is on a little more often: by about 1/m'. Write Z = sum of exp(-|v|/m'), of order m'.

Let A be the average number of on slots on the good side. A >= T/4.

## 3. The good route (`Good`, `Tower.rt`)

Along the bottom of the strips, on the good side of every copy that is on, straight on where a slot is off. A copy of level l + 1 costs two changes of side and its on slots, a blocked place costs 2V.
Average: at most V c_L + n, where c_0 = 2 and c_{l+1} >= 8 D_l + A c_l. The choice c_l = 2 (A + T/(320 Z))^l works.

## 4. Robots that toss coins (`Derand`, `Runs`, `Cut`)

There are finitely many scenes in the family, each with a weight. Some table of fixed choices (one action for each step and each state of the memory) does on average over the family at most as badly as the coins, for the quantity
"length after k commands, plus a fine Q if the wall is not reached"; k is taken so large that the fine is almost never paid. From now on the robot is such a table.
Its path in two scenes is the same until it touches a place where the two scenes differ.

*The stronger robot* (`Strong`). Here the coins are a point of any probability space. For fixed coins the walk is a path in every scene, and by its definition (`Walk.online`) it is the same in two scenes until it touches a box that is
in only one of them; that box is a place where the two scenes differ. So sections 5 to 9 give, for fixed coins, a lower bound for the average over the family of the time to the wall; then average over the coins. No table is needed.

## 5. From the path to a walk on a grid (`Path1`, `Path2`)

After i half units of time let P_i = (z, a) be the corridor and strip that the path visited last. Then z changes by at most 1 in a step; a step from z to z + 1 within a strip passes the place between them; if that place is blocked, this cost V.
A change of strips costs the gap of the highest level that changes. Every blocked place is charged only once, and so
V (cost of the walk) <= length of the path. The walk does not depend on places that it has not passed or stood next to.

## 6. The cost of a copy (`Walk1-3`, `Step`, `Charge`)

A copy is *opened* when the walk is in it for the first time and at one of its two ends. It is *active* from then on until the walk is at the other end (*crossed*) or leaves the strip (*abandoned*).
To an opened copy of level l + 1 we charge D_l/2 for every change of side while it is active, and what is charged to its on copies of level l that are opened. A blocked place that is crossed costs 1/3.

(a) At any time at most two copies of a level are active, so the sum of all charges is at most the cost of the walk.
(b) So a robot that changes sides S times inside a copy abandons at most 2 (S + 1) small copies.
(c) A small copy that is entered from the side, not from its ends, costs a change of side.

**Claim(l).** For everything outside the copy fixed, and every robot that opens the copy: average charge + M_l * chance(not crossed) >= R_l.

Here R_l = (1/3) B^l, D_l = 64 R_l, M_0 = 1/3, M_{l+1} = T R_l <= 4 R_{l+1}, and B = A + T/(160 Z). Level 0 is clear.

*Step.* Mirror the slots if the copy was opened from the right. For each slot t let s_t be the side opened first; the robot does the first openings in the order t = 0, 1, 2, ... If the copy is abandoned, the slots left over are charged
to M_{l+1} = T R_l. Claim(l) for each small copy, with everything else fixed, gives

    average >= R_l * (average number of on copies among the opened ones) + (D_l/2 - 2 M_l) S - D_l/2.

So it is enough that every robot has   R_l * (on copies) + (D_l/2 - 2 M_l) S >= R_{l+1} + D_l/2   on average (`TopIneq`).

## 7. One level (`Swap`, `Info`, `Top2-4`)

**Information lemma.** In every slot t:  P(s_t is bad) >= 1/4 - (3/2) K (1 + k E S + E h).  Here h is the number of slots with both sides opened and K = 24/m^2.

*Proof.* Fix W'. Exchange the bad side, and change the randomness so that the robot sees exactly the same: with e_t = +1 if s_t is bad and -1 if not, put x_t + e_t - e_{rho(t)} for x_t, so that W_t becomes W_t + e_t; and for a slot whose
second side is opened as well, shift zeta of that side by -2 e_t. This is an involution. If L is the weight after divided by the weight before, then E L = 1, and
P(s_t bad) = (1/2) E min(1, L) >= (1/2) E (1/2 - 3 (L - 1 - ln L)) = 1/4 - (3/2) E(-ln L).
E(-ln L) is a sum over the coordinates that were shifted, because no shift depends on its own coordinate; every term is at most K, since a shift by at most 2 changes ln p_m by at most 2/m and by second order on average.
The coordinate x_t is shifted only if s_t and s_{rho(t)} differ (or t = 0). Then the side changes between rho(t) and t, and each change of side is seen by at most k such t, one for each value of the lowest 1-bit. QED

A slot whose first opened side is bad is on with a chance larger by about 1/(10 Z), as long as the walks are not too far from 0, which m' >= 8000 (k+1) m takes care of. A second opening adds at least 1/4.
Together: R (on copies) + (D/2 - 2M) S >= R (A + T/(80 Z)), where the losses K k S and K h are paid by the changes of side and by the second openings, if 16 T k <= Z m^2.
Taking D_l/2 = 32 R_l away leaves R_{l+1} = R_l (A + T/(160 Z)), because T/Z >= 5120.

## 8. The numbers (`Params`, `Asym`)

k = 3j, T = 8^j, m = 2^j, m' = 8000 (3j+1) 2^j, M = 4 m', N = 8 m'. So T/Z is of order 4^j/j.
Per level the robot loses the factor (A + T/(160 Z))/(A + T/(320 Z)) >= 1 + 1/(320 Z) against the route, so after L of order j Z levels, L <= 245760000 j^2 2^j, the ratio R_L/(4 c_L) is at least 4^j/(10^12 j).
The size: 3 T^L <= exp(10^9 j^3 2^j). So log n is about 2^j up to powers of j, and the ratio is (log n)^2 up to powers of loglog n. This beats C (log n)^c for every c < 2.

## 9. The end (`Tower`, `Core`, `Strong`, `Proof`)

The robot pays at least V R_L on average over the family (being short of the wall counts 4 R_L, which is the fine Q/V), the route costs at most V c_L + n on average, and V = n. With a ratio r and 4 r c_L <= R_L this gives a contradiction.

## What it uses

The lower bound uses blindness. A robot that sees a whole column at a time would read the pattern on both sides at once.
