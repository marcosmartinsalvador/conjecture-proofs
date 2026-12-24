# Squares of side 1/2, 1/3, 1/4, ... fill a rectangle of the same area

**Theorem.** There are a, b > 0 with ab = π²/6 − 1 and, for every n ≥ 2, a square of side 1/n with sides parallel to the axes inside
[0, a] × [0, b], such that no two of the squares share an interior point.

This is a question of Meir and Moser (1968). The areas of the squares add up to π²/6 − 1, so nothing of positive area stays free.

**What is whose.** The plan follows, step by step, the paper "Packing all reciprocal rectangles into the unit square" (math-project-lean,
harmonic-rectangle-packing, 12 December 2026), which settled the twin question for the rectangles 1/n × 1/(n+1): the bins, rows that take squares
from the bins 4 to 19 places later, sixteen default heights, the load, the rounding lemma, the cutting of row ends into two rows, and a computed start up to 2³³. That paper builds
on Tao (2022, staggered grids) and Jiang (2026, rows and their ends). New here are: that it works for squares, with a start for them; the
Lean proof; and, to make that possible, simpler forms of three steps: one quantity that carries row ends from stage to stage without fractional parts (Section 4), a finite grid of cuts
in place of integrals (Section 7), and columns in place of one large box (Section 3).

**What is checked.** All of it is in Lean. Sections 1 to 8 show that after a good start all the other squares fit. Section 9 is the start: a computation with whole numbers that Lean's kernel goes through, and a proof in Lean that what it accepts is a real packing.

## 1. Free boxes and moves

At every moment finitely many squares are placed and the free part is cut into finitely many rectangles, the *free boxes*. Only their sizes matter. A *move* takes some
free boxes, places a finite set A of squares in them, and leaves new free boxes; the areas agree exactly. A move does not touch squares that lie already, nor other boxes. So moves can be made one
after another, or side by side in different boxes, and an infinite chain of moves whose sets A_0, A_1, ... are disjoint and contain every n ≥ 2 packs all squares. This takes
no limit argument: every square gets its place at a finite step and keeps it.

The moves used are: cut a box in two; put squares side by side along a box of height H ≥ 1/n and width W ≥ Σ 1/n. The second one leaves above the square n a *gap* of width 1/n and
height H − 1/n, and at the end a box of width W − Σ 1/n and height H.

## 2. Bins and stages

b(j) = 4096/j³. The *bin* j is the interval (b(j+1), b(j)]. The square n belongs to the bin of 1/n; L(k) = ⌈k³/4096⌉ is the first label in bin k or later. Bin k has about 3k²/4096 labels. J = 2¹⁵, and L(J) = 2³³.

The stages start at the bins q_0 = J, q_{i+1} = q_i + ⌈q_i/25⌉. The stage from q to q' places exactly the squares of the bins q, ..., q' − 1.

## 3. What a state looks like

Before the stage that starts with bin q the free boxes are

- *columns*: boxes of one common width v, 75/q² < v ≤ 150/q², with heights y_1, ..., y_r, at least one, and r v ≤ 2⁻¹⁰;
- *rows*: boxes W × H, each with a number m of squares that it will still take, mH ≤ W, and with H in a bin j ≥ q − 19.

Their areas add up to rest(q), the area of all squares from L(q) on.

## 4. The load

A row of bin j takes its squares from the bins j+4, ..., j+19. All of them are smaller than H by a factor between 1 − 60/j and 1 − 9/j, roughly, so m of them fit side by side and leave thin gaps.
If each of the m places asks for all allowed labels (those from bin q on) with the same weight, one label is asked for m/N, with N the number of allowed labels. For j ≥ q − 4 this is at most W(k−4)/48 for every label bin k.

The *load* of the label bin k ≥ q is

    Ω_k = Σ over the rows of [ m/N if bin k is allowed, else 0 ] + p_k(max(H, W − mH), H),
    p_k(l, s) = 5.3 · l · (1 − b(k−3)/(2s)) if s > b(k−3), and 0 otherwise.

The second term stands for the box l × H that will be left at the end of the row, and for everything that will come from it later (Section 7). It is additive in l and never more than 5.3 l.

**Claim, kept from stage to stage: Ω_k ≤ 0.992 for all k ≥ q.**

*It gives room for the labels*: in each bin the rows ask for fewer labels than there are.

*It gives room for the columns.* Multiply Ω_k by the area of the squares of bin k and add over all k ≥ q. A row alone gives at least WH/1.0045: if it still waits for all its squares, their areas and the last term
make up for its whole area. So the rows have area at most 1.0045 · 0.992 · rest(q) ≤ 0.9965 · rest(q), and the columns have at least 0.0035 · rest(q) ≥ 0.0035/L(q).
This is more than r v b(q−19), since r v ≤ 2⁻¹⁰. So there is always a column from which a strip v × h with h ≤ b(q−19) can be cut, as long as the strips cut in this stage have not used up more than the area balance says.

## 5. Sharing out the labels of a stage

The places of the rows with j + 4 < q' take part. In each bin the labels are split into groups of 512 to 1023 neighbours. A place asks for every allowed label with weight 1/N; the part of the weight that falls into bins from q' on means "wait".
A label for which the weights add up to c < 1 goes with weight 1 − c to a new strip v × b(k−4−d), where k is its bin and all d = 0, ..., 15 have the same weight.

These weights must become true choices, and for each window of heights the total width of the gaps must stay close to its average. Three lemmas do this.

- **Rounding** (of the type of Beck and Fiala). Let x_a ∈ [0, 1] have whole sums over the classes of a partition, and let C be a matrix in which the absolute values in every column add up to at most D.
  Then there are y_a ∈ {0, 1} with the same class sums, and every row of C changes by at most 2D.
- **Matching.** Places and labels are given in groups of equal size, at most 2^τ, and a pair (p, n) has a vector of effects with sum of absolute values at most t. Then places and labels can be matched inside the groups so that each coordinate of the total
  effect differs from its average by at most 4τt. (Halve the groups again and again; each halving is one rounding.)
- **Assignment.** Places choose a group or "wait" by rounding; then they are matched with labels; then the labels that are left over choose one of 16 strips by rounding. The total error is at most (10 + 4τ)t, here 50 t.

Here t is at most 2b(q), about 8192/q³, and the coordinates are, for all later bins, the widths of gaps in their windows and the numbers of places that wait.

## 6. The gaps are spread evenly

A gap of width w and height g becomes a new row at once. It is asked for by the label bin K if b(K−3) < g ≤ b(K−19), and then it adds at most w(K−4)/48 to Ω_K. So we need the total width of the new gaps with heights in this window.

*One row and one label bin k.* The heights H − 1/n for different n in bin k differ by at least b(k+16)². So at most (b(K−19) − b(K−3))/b(k+16)² + 1 of them lie in the window. The same count works for the sixteen default heights together: strips of different heights are so far apart that
their windows do not meet. Hence, on average over the choices of Section 5, one label bin gives at most 1/16 of that, times 1/n. (A row takes its labels from 16 bins; so does a label its strip.)

*All label bins.* With T = (K−19)³, only bins with 9T < k⁴ ≤ 60.16 T count, and bin k gives at most (1.0045/16) k³/T plus a very small term. The sum is at most

    (1.0107/16) · (60.17 − 9)/4 = 0.8081 .

The two bins at the ends of each stage are not averaged completely, and the rounding error is 800 b(q) for each stage that meets the window. Together this adds at most 0.0345, and less for larger K. **All gaps of all stages together add at most 0.8426 to any Ω_K**, and nothing at all for K ≤ 267000.

## 7. The ends

At the end of the stage a row with j + 19 < q' has got all its m squares. The box that is left, its *end*, has sides H and at most max(H, W − mH) plus the sum of the heights of its gaps. A gap for the label n is at most 60 · 4096/(k−19)⁴ high, and over a stage these heights add up to at most
181(1/q − 1/q').
The strips v × b(e) leave ends too: their long sides are at most v + b(e) each, and there are few strips.

**Cutting an end.** Let an end be l × s with s ≤ l. Cut it into ⌊l/s⌋ parts w × s with s ≤ w < 2s. Cut each part into two rows w × θs and w × (1−θ)s, with θ between 0.12 and 0.88.
On average over an even grid of values θ, these two rows add to Ω_k at most

    p_k(w, s) + (a small error).

Here is why. A row w × h with h in the window of k adds w(k−4)/48, and leaves ends that are at most h long: p_k(h, h) ≤ 5.3 h. The heights θs that lie in the window have a share of about (b(k−19) − b(k−3))/(0.76 s) of all θ, which gives
at most 2.65 w b(k−3)/s for the two rows together. And the average of θ, taken over θs > b(k−3) and with its factor 1 − b(k−3)/(2θs), is at most (1 − b(k−3)/s)/2, so the two rows leave at most 5.3 s (1 − b(k−3)/s) ≤ 5.3 w (1 − b(k−3)/s). The sum is
5.3 w (1 − b(k−3)/(2s)) = p_k(w, s). The rounding lemma then chooses one θ for each part, with an error of at most 280000/(qk) + 164000/q² for every k at once.

So the ends never grow: once l is counted with 5.3 l, everything that comes from it later is paid for.

## 8. Adding up

One stage from q to q' adds to Ω_K at most: the gaps of Section 6; 1030000/q'² if K < q' + 15 (places that wait); 280000/(q'K) + 164001/q'² (cutting the ends); 5.3 · (362(1/q − 1/q') + 9.95/q) (long sides of new ends). Since 1/q ≤ 26(1/q − 1/q'), the last three
parts add up over all stages to at most 0.1065. A good start (Section 9) has Ω_K ≤ 0.85 + 5.3 · 0.0065 + 0.0005 for K ≤ 267000 and Ω_K ≤ 5.3 · 0.0065 + 0.0005 for K > 267000. Hence for ever

    K ≤ 267000:   0.85 + 0.0350 + 0.1065 = 0.9915 ≤ 0.992,
    K > 267000:   0.8426 + 0.0350 + 0.1065 = 0.9841 ≤ 0.992.

 When the columns have become wider than 150/q'², each is cut into two of half the width. So the state after the stage is again as in Section 3, and all squares get a place.

In Lean: `Extend.lean`, theorem `claim_of_start`. The other files, in order: `Geometry` (1), `Bins` (2), `Frame` (1, 3), `Rounding`, `Assign`, `Share` (5), `Potential`, `Area` (4), `Window`, `Round`, `Sums`, `Total` (6), `Theta`, `Cut` (7), `Fills`, `Gaps`, `StageRows`, `Stage` (one stage), `Extend` (8).

## 9. The start

A **good start** places the squares 2, ..., 2³³ − 1 in a rectangle a × b with ab = π²/6 − 1 and leaves these free boxes:

- one box P × Q with 2⁻²⁰ ≤ P ≤ 2⁻¹⁰;
- rows W × H with 61/2⁴⁸ ≤ H ≤ 2⁻³³, such that for every l ≥ 2¹⁵ the rows with b(l+16) < H ≤ b(l) have total width at most 0.85 · 48/(l+15);
- ends l × s with s ≤ l and s ≤ 2⁻³³;
- the heights H of the rows and the long sides l of the ends add up to at most 0.0065.

The rectangle is 0.898117 × 0.718096; its first side is exactly 8089517809914715/2⁵³ (`Begin.lean`, `Proof.lean`). More than eight thousand million squares are too many to go through one by one. So
the start is written as a list of 1,425,325 *entries*. An entry is an interval of labels n, n+1, ..., n+k−1; the intervals follow each other and cover 2000, ..., 2³³ − 1 (`Tab.lean`, `TabOk.lean`). The
squares 2 to 1999 have places of their own.

**The machine.** `Check.lean` defines a small machine that works through a list of instructions, the *tape*. Its state is one free box in hand, a stack of other free boxes, the place of the next entry, the
total length of the ends and heights of the rows so far, and the load. All sizes are whole multiples of 2⁻⁹⁶, each with a bound for its error; every test is made on the safe side. The instructions are the moves of Section 1, for many squares at once:

- *a run*: put all squares of one entry side by side in the box in hand. The gaps above them, 1/(n+t) wide, become rows at once, or wait as boxes, or stay under a common ceiling;
- *a cut* of the box in hand into two, or into q equal rows;
- *an end*: the box in hand is put aside as an end;
- *a staggered grid*: r rows and c columns of squares with r·c labels, in blocks of columns. Neighbouring columns hold r consecutive labels each. What stays free are strips at one side, the tops of the columns, and a
  small cell between any four squares. This is the grid of Tao (2022) and of the paper on the twin question, with a proof of its own in `Grid.lean` and `GridForm.lean`.

**The load of a run without looking at each gap.** The heights of the k gaps of a run or of the tops and strips of a grid grow in t, and neighbours differ by at least a known δ. So a window of heights of length Δ holds at most
Δ/δ + 1 of them. The machine therefore adds, for a whole family at once, one number for the "+ 1" and one density. Only where the family is short does it go through the heights one by one. The numbers for the 262,144 bins from 2¹⁵ on
are kept in long words of 160 fields each, in a tree (`Load.lean`).

**The proof that the machine is right** is in the files `SoundBasic` to `SoundStep`, `SoundGrid1` to `SoundGrid6` and `Final`. In short: if the machine accepts, then there are moves from the real boxes of its first state to those of its last state, plus
rows and ends, that place exactly the squares of the entries used; and the rows and ends are as good as the numbers say (`part_sound`).

**The run.** The tape is cut into 102 parts, `P0` to `P101`. Each is one theorem, "the machine goes from this state to that one", which Lean's kernel proves by computing. At the end of each part the load is written down as a list of caps, rounded up,
and the next part begins with an empty account. After the last part all entries are used, no box waits, the box in hand is P × Q with P about 6.0 · 10⁻⁶ and Q about 6.1 · 10⁻⁶, the load is at most 0.8459 and the ends and heights add up to 0.006466.

The squares 2 to 1999 (`Begin.lean`, `Seed.lean`) are placed one by one, with exact fractions: each goes into the corner of a free box, which is then cut into two. The boxes that are left are the first state of the machine.

`Proof.lean` joins the 102 parts and gives the theorem.

How the start was found, a long search by programs, does not matter for the proof and is not described here.
