# Squares of side 1/2, 1/3, 1/4, ... fill a rectangle of the same area: first version

*This is the proof on paper that was published first. The proof that is checked in Lean, with another start and another rectangle, is [here](../PROOF.md).*

**Theorem.** There are a, b > 0 with ab = π²/6 − 1 and, for every n ≥ 2, a placement of a square S_n of side 1/n with
sides parallel to the axes inside [0, a] × [0, b], such that no two of the squares share an interior point.

This is a question of Meir and Moser (1968). The areas of the squares add up to π²/6 − 1, so they cover the whole rectangle except a set of
area zero.

**What is whose.** The proof follows, step by step, the paper "Packing all reciprocal rectangles into the unit square" (math-project-lean,
harmonic-rectangle-packing, 12 December 2026), which settled the twin question for the rectangles 1/n × 1/(n+1). Sections 1 to 8 are its extension
argument with its constants, written out again for squares; one limit is changed (0.011 in place of 0.010). Section 9 follows its computed start: about two thousand
figures first, then rows and staggered grids, with whole numbers over a power of two. That paper builds on Tao (2022, staggered grids) and Jiang (2026, rows and their ends).
New here are the check that every step holds for squares, the first 1998 squares with their exact sides, the way the gaps are chosen and the long thin boxes are cut,
the programs, which were written from a plain description by a session that had not seen theirs, and so the answer for squares.

**Known before.** For squares from 1/n = 1/(3·10^8) on, a preprint of J. Li (Hexagon 2612.03287, 17 December 2026) packs them perfectly; it was withdrawn after the paper above appeared. For all n ≥ 2, Letian Cheng posted an answer for two other rectangles on 24 December 2026 (github.com/LetianCheng-Math/harmonic-squares), with the same method; it was found here only after this proof was finished.

**What is taken from others without proof:** only Σ 1/n² = π²/6 and Machin's formula for π. The steps that follow the paper above are proved again here.

**How it is checked.** Sections 1 to 8 are a written proof; `code/scalar_bounds.py` checks its 51 numerical inequalities with exact
fractions. Section 9 is a computation with whole numbers: 2^33 squares are placed one after another. In this form it is far beyond what Lean's kernel
can replay. A version with a shorter start is being put into Lean; that is not finished.

## 1. The extension theorem

M = 2^33, T = 1/M, J = 45000, J* = J − 19, B = T J³, b_j = B/j³ (so b_J = T). The **bin** j is the interval (b_{j+1}, b_j].

A **row** is a free rectangle with sides H ≤ W (height, width); it belongs to the bin of H. *Ordinary* rows are the gaps above placed squares
and the rows given at the start; *split* rows are cut from the ends of other rows; *main* rows are cut from one large free box, the
reservoir. Ordinary and split rows have bins j ≥ J, main rows may start at J*. For ordinary and split rows, the **load** at ℓ ≥ J is

    F_ℓ = Σ_{ℓ ≤ j < ℓ+16} (j/48) · (sum of the widths W of all rows of bin j).

A row counts from the moment it exists, also after it has been filled. Main rows do not count, the gaps in them do.

**Theorem A.** Let a, b > 0 with ab = π²/6 − 1. Suppose that S_2, ..., S_{M−1} are packed in [0, a] × [0, b] and that the rest is cut into
finitely many rectangles:
- a reservoir P with sides x0 ≤ y0, x0 ≥ 0.4√T, y0 ≤ 2√T, x0 y0 ≤ 0.55 T;
- initial rows with 60.4 T/J < H ≤ T, for which F_ℓ ≤ 0.87 for all ℓ ≥ J;
- initial end pieces, with shorter side at most T;
- the sum of the long sides of the initial end pieces and of the ends that the initial rows will leave (Section 2) is at most 0.011,
  and that of the short sides at most 0.006, whichever squares are put into the rows.

Then the packing extends to all n ≥ 2, without moving any square.

## 2. Filling a row

Write s_n = 1/n. The square n ≥ M belongs to bin k if s_n lies in it; then k ≥ J. A row of bin j that is not a main row receives
m = ⌊W/H⌋ squares from the bins j+4, ..., j+19. The number N_j of such squares satisfies

    N_j ≥ ((j+20)³ − (j+4)³)/B − 1 ≥ 48 (j+1)³/(Bj),   so   m/N_j ≤ jW/48,                                             (1)

because (j+20)³ − (j+4)³ = 48(j+12)² + 1024, B < 48·21·J and 1/H < (j+1)³/B. If each row asks for each of its N_j candidates with weight
m/N_j, then the total asked of one square is at most the load of one window; windows that begin before J are contained in the one at J.

A main row has a nominal bin j ≥ J* and height exactly b_j; a square of bin k may be put in it if 4 ≤ k − j ≤ 19.

In each case s_n ≤ b_{j+4} < H. The squares stand side by side on the long side of the row, and they fit since m s_n < mH ≤ W. Above the
square n there is a gap of width s_n and height g = H − s_n: a new ordinary row. At the end of the row a rectangle of sides H and e is
left. With s_n > b_{j+20} we get

    9B/(j+4)⁴ ≤ g ≤ 60B/j⁴,    g/H ≤ 60/j < 0.00135,    g ≤ 0.00134 M^{1/3} n^{−4/3},                                      (2)
    0 < e ≤ H{W/H} + (60/j) W        (rows that are not main; {x} is the fractional part).                                  (3)

For (2), integrate 3B/u⁴ over [j+1, j+4] and over [j, j+20], and use j+20 > J(n/M)^{1/3}. For (3), use s_n ≥ (1 − 60/j)H. New ordinary
rows have g ≤ 60.11 T/J, and initial rows have H > 60.4 T/J, so sixteen consecutive bins never contain both kinds.

## 3. A rounding lemma

**Lemma.** Let variables in [0, 1] be divided into groups with integer sums, and let C be a finite matrix with one column per variable, each
column of absolute sum at most D. The variables can be changed to zeros and ones so that all group sums stay the same and every coordinate of
C·x changes by at most 2D.

*Proof.* Keep the variables that are 0 or 1. If f > 0 are left, each group that has one of them has at least two, so there are at most f/2 such
groups; and fewer than f/2 rows of C have absolute sum more than 2D on these f columns. So some nonzero direction keeps those group sums and those
rows. Move along it until one more variable is 0 or 1, and repeat. A row that is no longer kept has absolute sum at most 2D on the free variables,
so from then on it changes by at most 2D. ∎

## 4. Order of the decisions

q_0 = J*, q_{i+1} = ⌈1.02 q_i⌉, t_i = b_{q_i}. Stage i is the set of bins q_i ≤ j < q_{i+1}, for rows and for squares. In turn, for i = 0, 1, ...:
1. *first assignment*, for the ordinary and split rows of stage i (the squares they ask for are in stages i and i+1);
2. *second assignment*, for the squares of stage i (all requests for them are known, since j ≤ k − 4);
3. if i ≥ 1, *building stage i−1*: fill the rows of stage i−1, main rows included, in order of their bins; then cut all ends made in this
   stage into split rows (Section 7), in one batch. The initial end pieces belong to the batch of stage 0.

The ends of building stage i have short side at most t_i. The rows cut from them have height at most 0.88 t_i, and by (2) so do the new
ordinary rows. As 0.88·1.0201⁶ < 1 this is below b_{q_{i+2}}: every new row belongs to a stage whose first assignment is still to come. No
decision is ever changed.

## 5. The assignments

Assume that up to now the total asked of each square is at most 0.98; Section 8 shows that this never fails.

Divide the squares of each bin into groups of 1024 to 2047 (a bin has more than 570000). To "square n goes into a row of height H" belongs an
*output vector*: the number s_n at the bin of H − s_n, zero elsewhere. The *default vector* of a square of bin k is the average of its output vectors
for the sixteen heights b_{k−4}, ..., b_{k−19}.

**First assignment, places to groups.** Give each of the m places of a row the weight a/N_j on each candidate group of size a. Attach to
the choice of a group (i) the mean output vector over the group minus the mean default vector, divided by t_i, and (ii) the number 2 at a
coordinate of that group. Column sums are at most 4. By the lemma (group sums: one choice per place) every place gets one group, each output
coordinate moves by at most 8t_i, and each group gets at most 4 places more than its share. At most two stages of rows ask for the same group,
so it gets at most 0.98a + 8 ≤ a places. Fill it up to a places with *default* places.

**Second assignment, places to squares.** For all groups of the squares of stage i together: halve each group, with sizes as equal as possible, and
let each place choose the left half with the weight given by the sizes; the group sums are the sizes of the left halves. The columns are the
differences of mean output vectors (default vectors for default places), of absolute sum at most 2t_i, so the error is at most 4t_i. After at
most 11 halvings each place has its own square. At last each default place chooses one of its 16 heights; error at most 2t_i. So the second assignment
moves each output coordinate by at most 46t_i, and both together by at most 54t_i.

The default squares of nominal bin j are the ones that go into the main rows of height b_j.

**Comparison.** At any moment, take all squares in the full windows of the rows that have had their first assignment, and all bins that have had the
second. With p_r = m_r/N_j for the row r, D_r its set of candidates, V_{rn} the output vector of square n in row r and B_n the default vector,

    Σ_n B_n + Σ_r p_r Σ_{n ∈ D_r} (V_{rn} − B_n) + (all errors so far)                                                     (4)

is the output of the actual choices, where groups without second assignment count with averages and are filled up with default places. This is an
identity along the history that has happened, even though earlier choices influence later rows. All gaps that already exist are in it, and the other
terms are not negative. So (4) bounds the widths of all new ordinary rows, bin by bin. An error at a coordinate is zero if none of the options in play has
that coordinate.

## 6. The load of the new ordinary rows

Fix ℓ ≥ J and put x = b_{ℓ+16}, z = b_ℓ, Δ = z − x, L = 48/(ℓ+15). Then F_ℓ ≤ (width of the rows with height in (x, z])/L.

**The averages in (4).** In bin k the row r has weight p_r on each square, and π_k = 1 − Σ p_r ≥ 0 is left for the default. Charge the output of a row in
(x, z] in equal parts to its sixteen candidate bins. If k is one of them, all candidates have s_n > b_{k+16}, neighbours differ by at least b_{k+16}²,
so at most Δ/b_{k+16}² + 1 of the values H − s_n lie in (x, z], each with width at most b_{k−19}. For the default squares of bin k look at all values b_{k−d} − s_n,
4 ≤ d ≤ 19, together: for one d neighbours differ by at least b_{k+1}², and between consecutive d there is a distance of at least

    (b_{k−4} − b_{k−3}) − (b_k − b_{k+1}) ≥ 48B/(k+1)⁵ > b_{k+1}²,

as 48(k+1) > B. So the same count holds for all sixteen heights at once. The weights are p_r/16 and π_k/16, and Σ p_r + π_k = 1. So bin k is charged at most

    (b_{k−19}/16)(Δ/b_{k+16}² + 1) ≤ (1.004 Δ/b_k + 1.002 b_k)/16.                                                          (5)

By (2), a bin k that is charged, or whose group or square has an option with output in the window, satisfies

    k ≥ J   and   u := (9B/z)^{1/4} ≤ k ≤ v := (60.11 B/x)^{1/4}.                                                           (6)

If there is such k, then Σ k³ ≤ ((v+1)⁴ − u⁴)/4, and with Δ/(xL) < 1.0007, x/z > 0.9989, (1+1/v)⁴ < 1.0001 the first term of (5) adds up,
after division by L, to at most (1.004·1.0007/64)(60.11·1.0001 − 9·0.9989) < 0.803.

**The rest.** Let U = max(J, u). Then ℓ ≤ 770000 (U/J)^{4/3}. The second term of (5) gives at most
1.002 B/(32 L (U−1)²) ≤ 1.002 TJ/(32(1−1/J)²) · 770015/48 < 0.0027. An assignment in stage i can only matter if q_{i+1} − 1 + 19 ≥ U, so
q_i ≥ (U−19)/1.0201, and these t_i add up to at most 1.065 T (J/U)³/(1 − 1.02^{−3}). The errors in sixteen bins, divided by L, are at most

    58 · 1.002 · 16 · 1.065 T/(1 − 1.02^{−3}) · 770015/48 < 0.0322.

Together this is less than 0.84. A window contains new ordinary rows or initial ones, never both, so

    F_ℓ(all ordinary rows) ≤ 0.87.                                                                                       (7)

## 7. The end pieces

The initial end pieces, and the ends of ordinary and main rows, are called *roots*. Filling a split row makes one new end, its *child*. (The gaps above
the squares in it are ordinary rows, counted in Section 6, and their ends are roots.)

**The cut.** Let a piece have sides s ≤ W with s ≤ t_i. Divide W into p = ⌈W/(20s)⌉ equal parts of width w; then s ≤ w ≤ 20s and ps ≤ s + W/20. Cut each
part into two rows of width w and heights h = θs and (1−θ)s, with 0.12 ≤ θ ≤ 0.88.

**One window, average θ.** Fix ℓ and x, z, L as before. Let A = 2.55, C = 1.90, η = 0.00135 and

    V(W, s) = A W + C s if s ≥ x, and 0 otherwise;     D(h, w) = A h + C h{w/h}.

By (3) the child of a row h × w has long side at most h + ηw, and short side at most both h and h{w/h} + ηw. So its V is at most
D(h, w)·1[h ≥ x] + (A+C)ηw·1[s ≥ x]. Claim: for θ uniform in [0.12, 0.88], and the sum over the 2p rows,

    E Σ ( (w/L)·1[x < h ≤ z] + D(h, w)·1[h ≥ x] ) + 2(A+C)ηW·1[s ≥ x] ≤ V(W, s).                                              (8)

*Proof.* Let s ≥ x and t = x/s. If t > 0.88 the average is 0 and the claim is clear. Let t ≤ 0.88. The first part is at most
2ΔW/(0.76 sL) ≤ 2.64 tW. For one part, the average sum of the heights that are ≥ x is sR(t), with R = 1 for t ≤ 0.12 and
R = (0.88² − t²)/0.76 for t ≥ 0.12. For y ≥ 1 and k = ⌊y⌋,

    2∫_0^1 u{y/u}du = 2y − k − y² Σ_{n>k} n^{−2} ≤ 0.56:

n^{−2} ≥ 1/(n−0.45) − 1/(n+0.55) for n ≥ 3 bounds the tail by 1/(k+0.55) for k ≥ 2, and by 1/4 + 1/2.55 > 1/1.56 for k = 1; then take the largest value of the
quadratic. With y = w/(0.88s) this gives E(h{w/h} + h'{w/h'}) ≤ (0.56·0.88²/0.76)s < 0.58s for the two heights h, h', and it is also at most sR(t) when only heights
≥ x count. So the left side of (8) is at most 2.64tW + (A R + C min(0.58, R))(s + W/20) + 2(A+C)ηW. The inequality is linear in s/W ∈ [0, 1], so look at the ends.
The terms with W/20 and η together are at most 0.194615 W. At s/W = 0 there is room A − 2.64·0.88 = 0.2268. At s/W = 1 there is room
A(1−R) + 0.42C − 2.64t ≥ 0.42C − 2.64²·0.76/(4A) − A·0.12²/0.76 > 0.230, by 1 − R ≥ (t² − 0.12²)/0.76. ∎

**All windows at once.** For each part cut the interval of θ wherever one of the two heights crosses the boundary of a bin or one of the two numbers ⌊w/h⌋ changes.
These are finitely many intervals, and on each of them all quantities in (8) are linear in θ, for all ℓ at the same time; so choosing the midpoint of
an interval with weight proportional to its length gives the same averages. Use the rounding lemma to choose one midpoint for each part of the whole batch
of stage i, with two coordinates per bin j: the widths w divided by 20 min(t_i, b_j/0.12), and the numbers D(h, w) divided by (A+C)b_j. Columns have sum
at most 4, so each coordinate moves by at most 8. For one window and all stages the first kind of error is at most

    (8·16·20/L) Σ_i t_i^{2/3} (b_ℓ/0.12)^{1/3} ≤ (8·16·20 T/48)(J³/J*²)(1+15/J)/(0.12^{1/3}(1 − 1.02^{−2})) < 0.0147,

the second at most 8(A+C) Σ_i Σ_{j ≥ q_i} b_j ≤ 8(A+C)B/(2(J*−1)²(1 − 1.02^{−2})) < 0.0025.

Add (8) over all pieces that have been cut. The V of each child is paid by its parent. If R and S bound the sums of the long and of the short sides of
all roots, then at every moment

    F_ℓ(all split rows) ≤ 2.55 R + 1.90 S + 0.0172.                                                                      (9)

This also holds if a building stage is broken off and the ends made until then are cut in one last batch.

## 8. The reservoir, and why the process never stops

**Columns.** Cut P (width x0, height y0) into columns of width v_0 = x0/⌈x0/U_0⌉, U_0 = 0.8√(3T/J); then 0.98U_0 ≤ v_0 ≤ U_0. Let j_d = ⌈J* 2^{d/2}⌉.
When bin j_d is reached (d ≥ 1), halve the width of all columns. For j_d ≤ j < j_{d+1} the width v_d = v_0 2^{−d} is larger than b_j.

For the default squares of nominal bin j, cut a strip of height b_j from a column that is high enough, put squares side by side in it until the next one does not fit,
and go on in a new strip. In all strips of a bin but the last one the unused width is less than b_j; in the last one it is at most v_d. When the height of a column is
less than b_j, what is left of it becomes an end piece.

When bin j begins, every square of a bin k < j has been placed, for its nominal bin is at most k − 4. So before the halving at j = j_d the free area is at most
Σ_{1/n ≤ b_j} 1/n² ≤ b_j/(1 − b_j) ≤ 1.003 T 2^{−3d/2}. The sum of the heights of the columns goes down with each strip and at a halving goes up by
(area of the columns)/v_{d−1}. So the heights of all strips add up to at most

    0.55T/v_0 + Σ_{d≥1} 1.003 T 2^{−3d/2}/v_{d−1} ≤ (0.55 + 1.003/(2(√2−1))) T/(0.98U_0) < 0.00297,

and the unused widths of last strips to at most Σ_d (j_{d+1} − j_d)v_d ≤ U_0(√2 J* + 2) < 0.00449. The widths of the columns that were given up add up to at most x0.
So the roots from the reservoir have long sides of sum at most 0.00297 + 0.00449 + 2√T < 0.0075 and short sides of sum at most 0.00297 + 2√T < 0.003.

**Ends of new ordinary rows.** By (2) their heights add up to at most Σ_{n≥M} 0.00134 M^{1/3} n^{−4/3} ≤ 0.00134(3 + 1/M) < 0.00403. For such a row in bin j, above the square n,
60/j ≤ 0.00135 (H/T)^{1/3}, so the last terms of (3) add up to at most 0.00135 · 0.00134^{1/3} M^{4/9} Σ_{n≥M} n^{−13/9} < 0.00046. Their long sides have sum at
most 0.0045, their short sides at most 0.0041. With the initial part this makes R ≤ 0.011 + 0.0075 + 0.0045 = 0.023 and S ≤ 0.006 + 0.003 + 0.0041 = 0.0131. By (7) and (9)

    F_ℓ(ordinary and split rows) ≤ 0.87 + 2.55·0.023 + 1.90·0.0131 + 0.0172 = 0.97074 < 0.98.                              (10)

By (1), this is what Section 5 needs for the next first assignment.

**The reservoir does not run out.** Suppose a strip is needed for bin j and no column is high enough. Give up all columns and cut the ends that have not been cut yet in one
last batch; (10) holds. All the free area now lies in ordinary and split rows that are not filled. The rows of bins below j have been filled, so these have bins at least
u = max(j, J). By (10) in the windows at u, u+16, u+32, ..., their area is at most

    0.98·48B Σ_{d≥0} (u+16d)^{−4} ≤ 0.98(1 + 48/u) b_u < 0.982 b_j.

But all squares placed so far have n < M or a bin k ≤ j+19, so all squares with 1/n ≤ b := b_{j+20} are still to be placed. Their area is at least
1/⌈1/b⌉ ≥ b/(1+b) > 0.998 b_j. The free area equals the area of the squares that are left, because ab = π²/6 − 1 and every cut was exact. This is a contradiction.

Each stage has finitely many rows, squares and pieces. By (10) no first assignment fails, and no strip is missing, so every square is placed after finitely many steps. This proves
Theorem A. ∎

## 9. The start

It remains to place the squares 2, ..., M−1 so that Theorem A applies. This is done by computer, with whole numbers only. The programs are in `code/`.

**Squares 2 to 1999** (`code/trace.txt`, replayed by `code/replay.py`). The rectangle has a = 50429/50000 = 1.00858 and b = (π²/6 − 1)/a = 0.63945. Each square is put
in a corner of a free box, and one cut divides the rest of that box into two boxes. The file says which box and which cut. All sides are numbers p + q·b with p, q rational, and
they are computed exactly; comparisons use an enclosure of π² by rational numbers of width below 10^−100. There remain 1995 free boxes. The largest one is the reservoir. `replay.py`
also checks that the areas add up exactly, as polynomials in b, and writes every side as a pair of integers l ≤ h with the side in [l, h]/2^112.

**Squares 2000 to M−1** (`code/place.cpp`). Before that, each free box more than 1000 times as long as high is cut into 64 equal parts, and each part into two rows of different
heights. Then the labels are taken in order. If a waiting box is due and its sides are large enough, it is filled with consecutive squares, side by side: the gap above
each square and the end of the row are new free boxes. Otherwise the label goes to a list. When the list has enough labels to reach across the short side of the reservoir, they are put in a
*staggered grid* of at most 32 rows, in a strip cut from that side of the reservoir. When a box is due, how many rows a grid has, and so on, is decided with ordinary floating-point numbers. This
does not matter for the proof, because the program then tests that every square fits.

**The staggered grid.** Take r rows and c columns, tile (i, j) with side s_ij being label number i + jr of the list, so that s_ij decreases in i and in j. In a strip of width X and height Y put
X_ij = X − Σ_{v≥j} s_iv, Y_ij = Σ_{u<i} s_uj, and the tile (i, j) at [X_ij, X_{i,j+1}] × [Y_ij, Y_{i+1,j}]. It fits if X_00 ≥ 0 and Y_{r,0} ≤ Y. X_ij increases with i and j; Y_ij increases with i and decreases with j.
So two tiles in different rows are separated by a vertical line if the one in the higher row has the larger column number, and by a horizontal line otherwise. The rest of the strip is exactly
- [X_{i−1,j}, X_ij] × [Y_ij, Y_{i,j−1}] for 1 ≤ i < r, 1 ≤ j < c;
- [0, X_i0] × [Y_i0, Y_{i+1,0}] for each i, up to Y in the last row;
- [X_{r−1,j}, X_{r−1,j+1}] × [Y_rj, Y] for each j.

To see this, add the rows one by one. The region covered after i rows is bounded above by a staircase with heights Y_i0 ≥ Y_i1 ≥ ...; moving its steps from X_{i−1,j} to X_ij adds the boxes of the first kind, and then row i with the
box at its left gives the next staircase. Labels left over at the very end stand side by side in one more strip.

**Enclosures.** A length known to lie in [l, h]/2^112 is stored as the pair of integers (l, h), and 1/n as ⌊2^112/n⌋ and that plus one. Sums and differences are taken with the safe ends, and overflow is tested. A square is
placed only if the upper end of what is needed is at most the lower end of what is there; a difference is formed only if it is certainly not negative. At the end the program tests that exactly M − 2000 squares were placed.

**The account.** At the end each free box except the reservoir is an initial row if the enclosure proves 60.4 T/J < H ≤ T and that H lies in one bin; all others are initial end pieces, cut into ⌈H/T⌉ equal strips if they are higher than T.
For each bin the program adds up the widths W, and max(H, e) and min(H, e), where e = W − k b_{j+20} with k = max(1, ⌊W/H⌋) computed so as to be an upper bound for the end that the row can leave. `code/verdict.py` then checks the conditions of
Theorem A with whole numbers of any size. As an extra test the program adds up the areas of all free boxes: M times the sum is 1.000000000058, as it should be.

**Result** (24 December 2026). 6,152,633,645 squares went into 29,324,451 rows and the other 2,437,298,947 into 3071 grids and one strip. There are 6,251,785,871 initial rows, and

| | found | limit |
|---|---|---|
| largest load F_ℓ (ℓ = 287398) | < 0.83533 | 0.87 |
| long sides of all ends | < 0.01038 | 0.011 |
| short sides of all ends | < 0.00557 | 0.006 |
| √M x0 | > 0.62243 | at least 0.4 |
| √M y0 | < 0.62278 | at most 2 |
| M x0 y0 | < 0.38764 | at most 0.55 |

So Theorem A applies, and the theorem is proved. ∎

## References

- A. Meir, L. Moser, On packing of squares and cubes, J. Combin. Theory 5 (1968) 126-134.
- Packing all reciprocal rectangles into the unit square, math-project-lean, github.com/math-project-lean/harmonic-rectangle-packing (12 December 2026). The extension argument.
- L. Cheng, Perfect rectangle packings of the harmonic squares, github.com/LetianCheng-Math/harmonic-squares (24 December 2026).
- J. Li, a preprint on perfect packings of reciprocal rectangles and squares, Hexagon 2612.03287 (17 December 2026, withdrawn).
- Y. Jiang, Packing tails of reciprocal rectangles into squares of equal area, arXiv 2609.28791 (2026).
- T. Tao, Perfectly packing a square by squares of nearly harmonic sidelength, arXiv 2202.03594 (2022).
- M. M. Paulhus, An algorithm for packing squares, J. Combin. Theory Ser. A 82 (1998) 147-157.
