# Round tables of 3 and 4

**Theorem** (`Proof.lean`, `result : Claim`). Let every entry of a list of table sizes be 3 or 4.
Then OP(list) has a solution, except for the lists 3, 3 and 3, 3, 3, 3.

A solution for n people is a list of ⌊(n − 1)/2⌋ nights. Each night seats everybody at tables of the
given sizes, and every two people are neighbours on exactly one night (for even n, everybody misses one
fixed partner). This settles the Oberwolfach problem for these sizes. For other small tables it stays open.

Write a and b for the numbers of tables of 3 and of 4, and n = 3a + 4b. The order of the tables does not
matter (`Reorder.lean`). It is enough to seat everybody and to meet every pair *at least* once: the
number of sides then rules out a second meeting (`Counting.lean`).

## 1. At least 193 people

The construction is that of OpenAI's GPT-6.3 Astra, with fewer cases. Half of the
fillings below and all of section 2 were found with Claude.

**Frames** (`Frames`, `Seed*`, `Design*`, `AllFrames`). Points come in groups of even size g. A Kirkman
frame has, for each group, g/2 rows of triples; such a row covers every point outside the group once,
and two points of different groups are together in one triple. We need u groups of 12, and u groups of 12
with one group of 6, for all u ≥ 4. Small u: a few base rows and a rotation (32 cases), or frames
put together along a small design (35 cases). From 97 groups on: take q prime to 6 and the blocks
(y, x, x + y, x + 2y, x + 3y) modulo q, cut the last column to length, and use induction.

**Four people for each point** (`Inflate`). A triple becomes three parts of four people. In four nights all
pairs from different parts meet, either at four tables of 3 a night or at three tables of 4 a night. Call
three tables of 4 a *unit*. In each row any number of the triples can be units.

**Groups with extras** (`FillCheck`, `Fills*`, `Large`). Write n = 24m + h with 1 ≤ h ≤ 24. For even m
there are groups of 48 people only; for odd m the last one has 24. The h extra people belong to every group. For an
ordinary group we need 24 nights for the 48 + h people and ⌊(h − 1)/2⌋ nights for the 48 alone,
so that all pairs with somebody of the group meet, and no two extras do. With r = h mod 3 and
U = ⌊(48 + h − 4r)/12⌋, three kinds are used:

| kind | tables of 4 with the extras | without them |
|---|---|---|
| low | r | 0 |
| middle | r + 6 | 6 |
| top | r + 3U | 12 |

These 72 lists of nights are in `fills.jsonl` (36 of them are GPT-6.3 Astra's), and `python3 fills.py` checks them.

**Which kind where** (`Large`, theorem `large`). Let b = r + 3w and let L be the number of ordinary groups. If
w ≥ 4L, all are top. If w < 6, take ⌊w/2⌋ middle ones and the rest low. Otherwise ⌊w/4⌋ top ones, one
middle one if w mod 4 ≥ 2, and the rest low. The last group, with the extras, has a whole plan with r + 3e tables of
4, where e is what is left of w. It has 25 to 72 people, so section 2 gives this plan. The remaining tables of 4 on each
night come from units outside the group (`Assembly.lean`).

## 2. At most 192 people

There are 1,600 pairs (a, b) with 3 ≤ n ≤ 192. Two have no plan. The other 1,598 plans are in `plans.jsonl`, and
`python3 plans.py` checks each one night by night. Lean checks them again (`Wheel`, `WheelSound`, `Written`, `Rows`, `Plans*`).
Most are one or two nights and a rotation. The rest are written out in full for Lean. They come from

* a night for three groups of n/3 people in which only different groups meet, turned n/3 times, and then a
  plan inside each group (n = 141, 165, 189);
* the construction of section 1 with groups of 24 (n = 149, 157, 173, 181);
* one night, a rotation and three fixed people (n = 117, 141, 165 with only tables of 3).

They were found by computer searches, which are not part of the proof.

## 3. The two exceptions

Two tables of 3: of the three people at a table on the second night, two sat together on the first
(`Exceptions.lean`). Four tables of 3: the first two nights can be renamed to one of a few standard pairs, and
a finite search finds no three further nights (`Exclude` to `Orbits`, copied from `oberwolfach_many`).

## Files

`Statement.lean` is all a reader has to trust. `fills.py` and `lean_plans.py` write the
Lean files with the fillings and the plans. `python3 plans.py 3 5` prints the plan for 3 tables of 3 and 5 tables of 4.
