# White's conjecture on the genus of complete tripartite graphs

**Proved on paper; partly machine-checked.** In 1969 A. T. White conjectured a formula for
the smallest genus of an orientable surface on which the complete tripartite graph
$`K_{l,m,n}`$ can be drawn without crossings. This page proves the formula for all
sizes. A good part of the cases was already in print, and the specialists announced
many more without publishing proofs; a proof of the whole conjecture was found nowhere.
The proof was found by OpenAI's GPT-6.3 Astra, then reviewed with Claude. **The proof as a
whole is not machine-checked:** it is a written proof of about 1,200 lines, in many cases,
read line by line by a session that did not write it, and tested by the programs in
[`generator/`](generator/) and [`checkers/`](checkers/). No mathematician has read it.
**Since 18 and 19 December 2026 a large part is also checked in Lean:** the lower bound,
for all sizes, and the drawing of genus exactly W whenever the smallest part n is odd,
except for one family with a single vertex in the smallest part (n = 1, m even, m ≥ 4,
l ≡ 2 mod 4). The cases where n is even, and that family, are checked on paper only.

**Read:** [written proof](PROOF.md) · [idea of the proof](#idea-of-the-proof) · [how it was checked](#how-it-was-checked) · [is it new?](#is-it-new) · [Lean statement](Statement.lean)

| | |
|---|---|
| Kind | Full resolution: the conjecture as printed |
| Outcome | Proved: for all integers l ≥ m ≥ n ≥ 1, the orientable genus of $`K_{l,m,n}`$ is ⌈(l − 2)(m + n − 2)/4⌉ |
| Source | A. T. White, Ph.D. thesis (Michigan State University, 1969); printed as Conjecture 1 in M. N. Ellingham, C. Stephens and X. Zha, "The nonorientable genus of complete tripartite graphs", J. Combin. Theory Ser. B 96 (2006), and as display (1) in [V. Kurauskas, "On the genus of the complete tripartite graph K_{n,n,1}", arXiv:1612.07888](https://arxiv.org/abs/1612.07888) |
| Machine check | **Part of it** (18 and 19 December 2026). Lean accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) says: for all l ≥ m ≥ n ≥ 1, every drawing of $`K_{l,m,n}`$ on an orientable surface (given as a rotation system) has genus at least ⌈(l − 2)(m + n − 2)/4⌉; and when n is odd, some drawing has exactly that genus, except when n = 1, m is even, m ≥ 4 and l ≡ 2 (mod 4). **The cases where n is even, and those exceptions, are not in Lean.** See [how it was checked](#how-it-was-checked) |
| Review | The proof was found by GPT-6.3 Astra and reviewed with Claude, in a session that read all of it line by line on 11 and 12 December 2026 and found no hole; the constructions were rebuilt from the text by separate programs, and the resulting embeddings were verified by two programs that share no code with the construction. The Lean statement was compared with the conjecture by a Claude session that did not write it (2026-12-18, and again for the wider statement on 2026-12-19) |
| New? | The conjecture as a whole: no proof found anywhere. Part by part: partly anticipated. See [is it new?](#is-it-new) |

## Overview

The complete tripartite graph $`K_{l,m,n}`$ has three sets of vertices, the *parts*, of
sizes l ≥ m ≥ n. Two vertices are joined by an edge exactly when they lie in different
parts. A graph that cannot be drawn in the plane without crossings can still be drawn
without crossings on a surface with enough handles (a sphere with g handles is the
orientable surface of *genus* g). The *genus* of a graph is the smallest g for which this
is possible. Finding it is hard in general, and exact formulas are known only for a few
families. For the complete bipartite graph $`K_{p,q}`$ Ringel proved in 1965 that the
genus is ⌈(p − 2)(q − 2)/4⌉.

Delete from $`K_{l,m,n}`$ all the edges between the two smaller parts. What is left is
the complete bipartite graph $`K_{l,m+n}`$, so the genus of $`K_{l,m,n}`$ is at least

```math
W(l,m,n)=\left\lceil\frac{(l-2)(m+n-2)}{4}\right\rceil .
```

White's conjecture says that this is always the answer: the m·n deleted edges can be put
back without adding a single handle. The conjecture has been proved for many families of
sizes over fifty years (equal smaller parts, small cases, a large largest part, a part of
size one in most cases), and the matching statement for nonorientable surfaces was
settled by Ellingham, Stephens and Zha in 2006, with three exceptions. The orientable
conjecture stayed open; it is restated as open in a survey of 2023 and in a paper of
November 2026.

**This page proves the conjecture**: for all l ≥ m ≥ n ≥ 1 the genus of $`K_{l,m,n}`$ is
W(l,m,n).

**What a reader should weigh.** This is a proof on paper. It is long, it splits into
many cases with tables, and it was found by one AI model and reviewed by another. Only
part of it is checked by a proof assistant: the lower bound, and every case with an odd
smallest part except one family with n = 1 ([how it was checked](#how-it-was-checked)); the
cases where n is even, and that family, are proved on paper only, and no mathematician has
read the proof. The programs on
this page test the constructions on thousands of sizes; that they work for every size is
the written argument. A good part of the statement was known or announced before
([is it new?](#is-it-new)).

**Who did what.** The proof was found by OpenAI's GPT-6.3 Astra, then reviewed with
Claude. In more detail: GPT-6.3 Astra found the proof on 11 and 12 December 2026, in five
steps, working in the same project as the Claude sessions behind the other results in
this repository. After each step a Claude session treated the new part as it would any
other candidate: it read the proof line by line, had the constructions rebuilt from the
text and the embeddings verified by programs written without sight of Astra's programs,
and repeated the search for earlier work. That search found that more of the statement
was already in print than first thought, and this page says so. [`PROOF.md`](PROOF.md)
is Astra's text with the corrections of that review, which are listed at its end. The
programs in [`generator/`](generator/) are Astra's, unchanged. The two checkers in
[`checkers/`](checkers/), this page, and the separate write-up of one case in
[`both_odd/`](both_odd/) were made with Claude. The Lean proof of the lower bound and of the
cases with an odd smallest part was written with Claude on 18 and 19 December 2026, in two
stages; after each, a Claude session that wrote none of it checked its statement.

This page first appeared on 12 December 2026 for the case of two odd smaller parts only.
That first version, a self-contained proof of that case written from scratch with its
own programs, is kept in [`both_odd/`](both_odd/).

## The statement as printed

White's thesis (A. T. White, *The genus of cartesian products of graphs*, Ph.D. thesis,
Michigan State University, 1969) could not be read here. The conjecture is quoted from
three later papers, which agree.

M. N. Ellingham, C. Stephens and X. Zha, "The nonorientable genus of complete tripartite
graphs", J. Combin. Theory Ser. B 96 (2006), read in the authors' preprint of 6 October
2003, where it is attributed to White:

> **Conjecture 1.** The orientable genus of $`K_{l,m,n}`$, where $`l \ge m \ge n`$, is
> $`g(K_{l,m,n}) = \lceil (l-2)(m+n-2)/4\rceil`$.

V. Kurauskas, "On the genus of the complete tripartite graph $`K_{n,n,1}`$",
Discrete Math. 340 (2017), [arXiv:1612.07888](https://arxiv.org/abs/1612.07888), in the
introduction:

> White [17] conjectured in 1965 that the genus of a complete tripartite graph
> $`K_{n,r,s}`$ with $`n\ge r\ge s`$, satisfies
> $`g(K_{n,r,s}) = L(n,r+s) = \lceil (n-2)(r+s-2)/4\rceil`$.

P. Pulgam and N. Malavadkar, [arXiv:2611.32318](https://arxiv.org/abs/2611.32318)
(November 2026), Problem 9.3:

> White's conjecture states that $`\gamma(K_{l,m,n})=\lceil(l-2)(m+n-2)/4\rceil`$ for
> $`l\ge m\ge n`$.

The definitions, in other words than the papers'. $`K_{l,m,n}`$ is the graph described in
the overview; the three sizes are positive integers. The *orientable genus* of a
connected graph is the least g such that the graph can be drawn without crossings on the
closed orientable surface of genus g.

## What is proved

**Theorem** ([`PROOF.md`](PROOF.md)). Let l ≥ m ≥ n ≥ 1 be integers. Then the orientable
genus of $`K_{l,m,n}`$ is ⌈(l − 2)(m + n − 2)/4⌉.

Reading choices:

- **The range.** None of the three sources gives a lower limit for the sizes; a complete
  tripartite graph has three nonempty parts, so the conjecture is read for
  l ≥ m ≥ n ≥ 1, and the theorem covers all of that range.
- **Genus.** Orientable genus, as defined above. The proof works with rotation systems
  (a cyclic order of the neighbours at every vertex), which describe exactly the
  drawings of a connected graph on orientable surfaces in which every face is a disc; a
  drawing of smallest genus is always of this kind. This is a textbook theorem.
- **The lower bound is not ours.** That the genus is at least W(l,m,n) follows from
  Ringel's theorem of 1965, as in the overview. What is proved here is a drawing on the
  surface of genus exactly W(l,m,n), for every l ≥ m ≥ n ≥ 1. (The Lean proof of the lower
  bound does not use Ringel's theorem; it counts faces directly.)

**In Lean** (since 18 and 19 December 2026): the lower bound, for all sizes, and the
drawing of genus W(l,m,n) whenever n is odd, except when n = 1, m is even, m ≥ 4 and
l ≡ 2 (mod 4). **Not in Lean:** the drawings when n is even (sections 9 to 12 of the
proof), and that family with n = 1, where the proof on paper uses Kurauskas's theorem and
the start at the end of its section 7. See [how it was checked](#how-it-was-checked).

**What the proof takes from the literature.** Four statements, listed with their sources
at the end of `PROOF.md`: the correspondence between rotation systems and drawings;
Ringel's theorem; the "diamond sum", a standard way to glue two drawings, whose short
proof is included; and, only when the smallest part has one vertex and the middle part
is even, a theorem of Kurauskas (2017) that gives the drawing of $`K_{m,m,1}`$. All four
are refereed; the last was read in its arXiv version.

**Not part of the claim.** `PROOF.md` states one consequence at the end of its section 7,
a genus formula for certain products of graphs. It rests on a reduction in a preprint of
November 2026 that is not refereed and was not reviewed here.

## Idea of the proof

The full argument is in [`PROOF.md`](PROOF.md). Here is its shape. Call the two smaller
parts B (size m) and C (size n), and put s = m + n.

**Rows and squares.** In a drawing, the edges at a vertex of the largest part leave it in
some cyclic order, so that vertex gives a cyclic list of the s vertices of B ∪ C. Call
these lists *rows*. Conversely, take l rows and suppose every two neighbours u, v in a
row (in this order) are matched with two neighbours v, u in another row. Each matched
pair spans a square: row, u, other row, v. The squares glue to a closed surface carrying
$`K_{l,s}`$, provided that around each vertex of B ∪ C they form one fan and not several;
the proof calls this "the link is a single cycle". Counting faces, the genus is exactly
(l − 2)(s − 2)/4. The missing edges between B and C are then drawn as diagonals of
squares, at no cost, as long as every pair b, c sits at opposite corners of some square.
So the problem becomes: find l cyclic lists with a matching of this kind.

**Where the rounding goes.** The number (l − 2)(s − 2)/4 is an integer, a half-integer or
a quarter-integer, and White's formula rounds it up. The proof spends exactly that room:
a vertex whose squares form two fans in place of one costs half a handle to repair, and
one face with six sides in place of four costs a quarter. Each construction below allows
itself as many of these as the rounding gives, and no more.

**m rows by translation.** Take B = ℤ/m and one list of all residues that climbs by one,
jumps, and comes down by one. The m rows are its translates. The n vertices of C
("marks") are inserted at n places of the list, at the same places in every row; this
produces every b, c square at once. At the unmarked places a step b → b + 1 in one row
is matched with a step b + 1 → b in another. The fans at a residue are then described by
one permutation, the same for every residue, and its cycles can be read off. Where it
has too many cycles, the partners of two steps are exchanged along a matching of the
residues, which joins the cycles.

**More rows.** Gluing a drawing to Ringel's drawing of a complete bipartite graph along
one vertex of each (the diamond sum) adds rows and exactly the right number of handles,
as long as nothing is lost to rounding. So it is enough to build the drawings for l = m
and for the next few values of l, up to the first l at which (l − 2)(s − 2)/4 is an
integer. Passing from one l to the next is the delicate part: a few rows are cut and
reassembled into more rows, every old square is kept, and the bookkeeping shows that the
defect allowed at the smaller l is repaired at the larger.

**The cases.** What the list and the repairs look like depends on m and n modulo 4.

- *m and n both odd* (sections 2 to 6 of `PROOF.md`). One list, one exchange of
  partners, and a cut-and-reassemble step from l = m to l = m + 1. An independent
  write-up of this case, with its own programs, is in [`both_odd/`](both_odd/).
- *m even and n odd* (sections 7 and 8). The same kind of list, now with two steps of
  size two and a half-turn. A part of size one is handled by reduction to n = 3 and,
  for even m, starts from Kurauskas's drawing of $`K_{m,m,1}`$.
- *m odd and n even* (sections 9 to 11). Here quarter-handles appear. The rows are no
  longer translates of one list: near a few places they follow a table that repeats
  with period two along the rows. The proof checks the table on finitely many windows
  of rows and passes to all m by showing that removing four rows of the repeating part
  gives the same system for m − 4. For the 28 smallest sizes, where the tables do not
  fit, complete drawings are stored in a file and verified.
- *m and n both even* (section 12). A direct construction of twenty lines: the list
  (0, 1, …, h − 1, 2h − 1, …, h) with m = 2h, and one exchange of partners when
  (m − n − 2)/2 is odd. Here l = m needs no rounding at all.

## How it was checked

**The proof as a whole is not machine-checked.** The cases where the smallest part n is
even (sections 9 to 12 of the proof) and one family with n = 1 (m even, m ≥ 4,
l ≡ 2 (mod 4)) are a written proof only: their Lean version has not been done. The rest is
checked in Lean, in two stages: on 18 December 2026 the lower bound, for all sizes, and the
case where m and n are both odd (sections 2 to 5 of the proof, and n = 1 by other
constructions than section 6); on 19 December 2026 the case where m is even and n is odd
(sections 7 and 8, partly by other constructions), outside that family. For the rest, what
was done is the review described [below](#review-of-the-proof-on-paper).

### Machine check of the Lean part

The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository
on 19 December 2026 (`tools/check_lean.sh white_genus --require-sandbox`, about
14 minutes), printed:

```
ACCEPTED  slug=white_genus  result : Claim  (Claim as defined in conjectures/white_genus/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 8de1aaec7c55b92f   proof sha256: f25362f79841091f   files:Statement Orbits Lower Tight Diag Trans Extend AddRow Even SysAdd N1 Swap BaseList C2Base C2F4 C2F0 C2Small N1b TransPre OddKData OddKCyc Split OddKCert Repair OddK TransVar GapData GapCyc GapCert Seeds Gap BothOdd OrbSwap DSum RingelSeeds Ringel N1Even TransSplit NatTrans HalfOne HalfThree Sec7 Repair2 NatSplit QuadPair QuadThree QuadOne QuadTop Sec8 DiagLocal SplitC DiagHex Repair3 Sec8Low Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The same block, with the same fingerprints, was printed twice in the repository where the
work was done, once by the session that wrote the Lean proof and once by the session that
checked its statement; the Lean files here are copies of the files there, unchanged.
(`REVIEW.md` in the last line is the review file of that repository; what it found is
summarised here.) This output says that Lean's kernel accepts `result : Claim` with the
three standard axioms only. Whether `Claim` says what the conjecture says, for the part it
covers, is a judgement made by reading [`Statement.lean`](Statement.lean); see the check of
the statement below and [how results are checked](../../docs/verification.md).

**The statement** ([`Statement.lean`](Statement.lean), without its comments):

```lean
abbrev V (l m n : ℕ) : Type := Fin l ⊕ Fin m ⊕ Fin n

def part {l m n : ℕ} : V l m n → Fin 3
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 2

structure Rot (l m n : ℕ) where
  rot : V l m n → V l m n → V l m n
  nbr : ∀ v u, part u ≠ part v → part (rot v u) ≠ part v
  cyc : ∀ v u w, part u ≠ part v → part w ≠ part v → ∃ i : ℕ, (rot v)^[i] u = w

abbrev Dart (l m n : ℕ) : Type := {d : V l m n × V l m n // part d.1 ≠ part d.2}

def Rot.next {l m n : ℕ} (R : Rot l m n) (d : Dart l m n) : Dart l m n :=
  ⟨(d.1.2, R.rot d.1.2 d.1.1), fun h => R.nbr d.1.2 d.1.1 d.2 h.symm⟩

noncomputable def Rot.faces {l m n : ℕ} (R : Rot l m n) : ℕ :=
  (Finset.univ.image (fun d : Dart l m n =>
    Finset.univ.filter (fun e : Dart l m n => ∃ i : ℕ, R.next^[i] d = e))).card

def W (l m n : ℕ) : ℕ := ((l - 2) * (m + n - 2) + 3) / 4

def Claim : Prop :=
  (∀ l m n : ℕ, 1 ≤ n → n ≤ m → m ≤ l → ∀ R : WhiteGenus.Rot l m n,
    (l + m + n) + R.faces + 2 * WhiteGenus.W l m n ≤ (l * m + l * n + m * n) + 2) ∧
  (∀ l m n : ℕ, 1 ≤ n → n ≤ m → m ≤ l → n % 2 = 1 →
    ¬ (n = 1 ∧ m % 2 = 0 ∧ 4 ≤ m ∧ l % 4 = 2) →
    ∃ R : WhiteGenus.Rot l m n,
      (l + m + n) + R.faces + 2 * WhiteGenus.W l m n = (l * m + l * n + m * n) + 2)
```

Mathlib has no genus of a graph and no drawings on surfaces, so the statement uses the
usual combinatorial description of a drawing on an orientable surface, the one the proof on
paper uses as well: a *rotation system*, a cyclic order of the neighbours around every
vertex. `V l m n` are the vertices of $`K_{l,m,n}`$ and `part` says which part each lies in;
two vertices are joined exactly when their parts differ. In a `Rot`, `rot v u` is the
neighbour that follows u around v (`nbr`: neighbours go to neighbours; `cyc`: the neighbours
of v form one single cycle). A dart is an edge with a direction, `Rot.next` is the usual
face-tracing rule (after the dart from u to v comes the dart from v to the neighbour after u
around v), and `Rot.faces` counts its orbits, which are the faces. The genus g of the
drawing is then given by Euler's formula V − E + F = 2 − 2g, with V = l + m + n vertices and
E = lm + ln + mn edges; `Claim` writes it as V + F + 2g = E + 2. `W l m n` is White's number
⌈(l − 2)(m + n − 2)/4⌉, computed with natural numbers. `Claim` has two parts:

1. for all l ≥ m ≥ n ≥ 1, every rotation system has genus at least W(l, m, n): the lower
   bound;
2. when n is odd, some rotation system has genus exactly W(l, m, n), except when n = 1, m
   is even, m ≥ 4 and l ≡ 2 (mod 4). The statement says nothing about those exceptions;
   it does not say they fail.

Together they say that the genus of $`K_{l,m,n}`$ is W(l, m, n) whenever n is odd, outside
those exceptions. (On 18 December the second part asked for m and n both odd; that case
is part of the new one.)
That rotation systems describe every drawing of a connected graph on an orientable
surface, and that a drawing of least genus can be taken to be of this kind, is the
textbook theorem (Heffter, Edmonds, Youngs) that the proof on paper also uses; it is not
proved in Lean, and it is what links `Claim` to the genus of the graph.

**Check of the statement.** A Claude session that wrote none of the Lean files compared
`Statement.lean` with the conjecture as printed and with the opening of
[`PROOF.md`](PROOF.md) on 18 December 2026. To test the reading, it proved in Lean, from
`Statement.lean` alone, that `W` is the ceiling ⌈(l − 2)(m + n − 2)/4⌉ for all
l ≥ m ≥ n ≥ 1; that in every `Rot` the map `rot v` permutes the neighbours of v, so that a
`Rot` is a rotation system and nothing else; that face tracing is a permutation of the darts
and that the sets `Rot.faces` counts are exactly its cycles; and that `Claim` gives the
known small cases: a triangle ($`K_{1,1,1}`$) has a drawing with 2 faces and none with more,
$`K_{l,1,1}`$ is planar, and $`K_{3,3,3}`$ has genus 1 (18 faces at best). When the
statement was widened on 19 December 2026, the same session checked the new second part:
it proved that the exception clause leaves out exactly n = 1, m even, m ≥ 4,
l ≡ 2 (mod 4), and nothing else; that the second part of 18 December is a special case of
the new one; and that `Claim` now gives both bounds for $`K_{4,4,3}`$, $`K_{3,2,1}`$ and
$`K_{4,4,1}`$. That file imports only Mathlib, declares no axiom and leaves no step
unproved.

**How the Lean proof is organised.** Fifty-five files, 19,755 lines. Almost everything is
proved for all sizes by ordinary reasoning; the Lean kernel does a few finite computations:
the six starting drawings of section 5 of the proof (it checks that each list is a rotation
system and traces all its faces), four explicit lists for n = 1, the small tables of digits
of section 3, seven small drawings of complete bipartite graphs, and the drawings of
$`K_{6,6,5}`$ and $`K_{2,2,1}`$.

| File | What it does |
|---|---|
| [`Statement.lean`](Statement.lean) | the definitions and `Claim` |
| [`Orbits.lean`](Orbits.lean), [`Lower.lean`](Lower.lean) | the lower bound, from scratch: a weight on the darts shows 2F ≤ l(m + n) + 2mn, and V + E + F is even (face tracing is the product of two permutations), which gives the rounding |
| [`Tight.lean`](Tight.lean) | a drawing whose faces are triangles through the three parts and quadrangles of one kind (with one exceptional octagon when the count is 2 mod 4) has genus exactly W |
| [`Extend.lean`](Extend.lean), [`AddRow.lean`](AddRow.lean) | two more vertices in the largest part, for any drawing with m + n even (the diamond sum of section 1); one more vertex, by a local rule of the Lean session's own |
| [`Diag.lean`](Diag.lean), [`Trans.lean`](Trans.lean), [`TransPre.lean`](TransPre.lean), [`TransVar.lean`](TransVar.lean) | row systems (quadrangulations of $`K_{l,m+n}`$ given by rows), the diagonals that add the edges between the two smaller parts, and the translated systems of sections 2 and 3 |
| [`Even.lean`](Even.lean) | section 2 when (m − n)/2 is even |
| [`OddKData.lean`](OddKData.lean), [`OddKCyc.lean`](OddKCyc.lean), [`OddKCert.lean`](OddKCert.lean), [`Split.lean`](Split.lean), [`Repair.lean`](Repair.lean), [`OddK.lean`](OddK.lean) | section 2 when (m − n)/2 is odd and at least 3, with the repair of section 4 |
| [`GapData.lean`](GapData.lean), [`GapCyc.lean`](GapCyc.lean), [`GapCert.lean`](GapCert.lean), [`Seeds.lean`](Seeds.lean), [`Gap.lean`](Gap.lean) | m = n + 2: section 3, the six starting drawings of section 5 for m = 5, 7, 9, and section 4 |
| [`SysAdd.lean`](SysAdd.lean), [`N1.lean`](N1.lean), [`BaseList.lean`](BaseList.lean), [`C2Base.lean`](C2Base.lean), [`C2F4.lean`](C2F4.lean), [`C2F0.lean`](C2F0.lean), [`C2Small.lean`](C2Small.lean), [`Swap.lean`](Swap.lean), [`N1b.lean`](N1b.lean) | n = 1, by constructions other than section 6 of the proof (see below) |
| [`BothOdd.lean`](BothOdd.lean) | the case m, n odd, joined (the first stage) |
| [`OrbSwap.lean`](OrbSwap.lean), [`DSum.lean`](DSum.lean) | the diamond sum: two drawings glued at a vertex, with the count of faces |
| [`RingelSeeds.lean`](RingelSeeds.lean), [`Ringel.lean`](Ringel.lean) | Ringel's formula for $`K_{p,s}`$ (p, s ≥ 3) as an upper bound, by diamond sums from seven small drawings that the kernel traces; adding rows at Ringel's cost |
| [`NatTrans.lean`](NatTrans.lean), [`TransSplit.lean`](TransSplit.lean), [`NatSplit.lean`](NatSplit.lean) | translated systems given by formulas, and those with one split mark (section 8, "A split at a mark") |
| [`HalfThree.lean`](HalfThree.lean), [`HalfOne.lean`](HalfOne.lean), [`Sec7.lean`](Sec7.lean) | section 7: m ≡ 2 (mod 4) with odd n ≥ 3, every l ≥ m, with the drawing of $`K_{6,6,5}`$ |
| [`QuadPair.lean`](QuadPair.lean), [`QuadThree.lean`](QuadThree.lean), [`QuadOne.lean`](QuadOne.lean), [`QuadTop.lean`](QuadTop.lean), [`Repair2.lean`](Repair2.lean), [`Sec8.lean`](Sec8.lean) | section 8: 4 ∣ m with odd n ≥ 3, the split lists and the repair with two more rows, every l ≥ m + 2 |
| [`DiagLocal.lean`](DiagLocal.lean), [`SplitC.lean`](SplitC.lean), [`DiagHex.lean`](DiagHex.lean), [`Repair3.lean`](Repair3.lean), [`Sec8Low.lean`](Sec8Low.lean) | section 8 for l = m and l = m + 1: joining the two cycles at a split mark (one hexagonal face), and the repair with one more row |
| [`N1Even.lean`](N1Even.lean) | n = 1 with m even: m = 2 (the planar $`K_{2,2,1}`$), and m ≥ 4 with l ≢ 2 (mod 4), from the first stage by diamond sums |
| [`Proof.lean`](Proof.lean) | the two parts together: `theorem result : Claim` |

Where the Lean proof differs from the text:

- **The lower bound** is proved from scratch by counting faces, without Ringel's theorem.
- **One more row.** For some cases the text adds one vertex to the largest part by a
  diamond sum or by expanding a letter; the Lean proof uses one local rule on any drawing
  instead, which gives the same count.
- **Sections 2 and 3** are written in Lean with pairings and marks that depend on the
  residue where a step starts. Before the Lean files were written, programs compared these
  systems with the text's, as Astra's [`generator/rotations.py`](generator/rotations.py)
  builds them: for all odd (m − n)/2 ≥ 3 with m ≤ 33, and for m = n + 2 with m from 11 to
  41. The second is [`lean_programs/gap_model.py`](lean_programs/gap_model.py) (run it in
  `lean_programs/` as `PYTHONPATH=../generator python3 gap_model.py`); the first was not
  kept. Nothing in the Lean proof rests on them.
- **n = 1.** Section 6 of the text gets n = 1 from n = 3 by a diamond sum. The Lean proof
  does not follow it, so section 6 itself is not checked by Lean. For m ≡ 1 (mod 4) it
  uses a translated system with two marks and one added row; for m ≡ 3 (mod 4) it uses
  cyclic lists of residues found by a computer search on 18 December 2026 (two families
  and four single lists; [`lean_programs/base_lists.py`](lean_programs/base_lists.py)
  re-checks them). The case n = 1 was in print before (see [is it new?](#is-it-new)), and
  nothing new is claimed for these constructions.
- **Ringel's formula.** The text cites Ringel's theorem on the genus of $`K_{p,s}`$; the
  Lean files prove the upper bound they need, from seven small drawings. The lower bound
  of Ringel's theorem is not needed.
- **Sections 7 and 8** use partly different lists: for m ≡ 2 (mod 4), and for 4 ∣ m with
  n ≡ 1 (mod 4), lists with three steps that are their own partners, chosen so that no
  partner switch and no exchange of marks is needed. They were found and tested on small
  sizes with Claude. The repairs of section 8 are written as formulas, following the text's
  tables and Astra's program.
- **n = 1 with m even.** The text takes these from Kurauskas's theorem and from the start
  at the end of its section 7. The Lean files do not: they reach m = 2 and, for m ≥ 4,
  every l ≢ 2 (mod 4), from the first stage by diamond sums. The family l ≡ 2 (mod 4)
  needs a starting drawing with no rounding loss that the Lean files do not have, which is
  why it is left out of `Claim`.

### Review of the proof on paper

Everything above that is not in Lean, that is every case where n is even and the family
with n = 1 named above, rests on the written proof and this review, done on 11 and 12 December 2026, before any of it was
in Lean. It covered the whole proof:

1. **A review of every part.** A Claude session that had not written the proof read
   GPT-6.3 Astra's text line by line, trying to break it, in four rounds as the proof
   grew, and recomputed its tables of paths and owners by hand. It compared the
   statement with the three printed versions quoted above. It found no hole; the
   corrections it asked for were matters of wording, and are listed at the end of
   `PROOF.md`. The shortest part, the twenty lines for two even smaller parts, was
   checked in full by hand, because a short argument for cases that specialists
   announced and never published deserves the most suspicion.
2. **The constructions rebuilt from the text.** Six times, once for each group of
   sections, programs were written from the words of the proof, without using Astra's
   programs (for section 11 they took its table of words from the file, since the text
   did not print it then). They rebuilt every construction and found each claim true in
   every case tried: for example, for two odd parts, all 436 pairs 3 ≤ n ≤ m ≤ 61 with
   (m − n)/2 ≠ 1 and every odd m from 11 to 61 with (m − n)/2 = 1; all 465 pairs of even
   numbers n ≤ m ≤ 60; the tables of sections 10 and 11 for every odd m up to 81; the
   removal of four rows for m from 45 to 121.
3. **The embeddings verified independently.** Two programs that share no code (one in
   Python, one in C), written from a specification, took the rotation systems printed by
   Astra's generator and checked for each that the graph is exactly $`K_{l,m,n}`$,
   traced its faces and computed the genus. In the review they made 17,461 such checks
   (some sizes more than once), in all sixteen classes of (m, n) modulo 4 and up to
   $`K_{249,249,242}`$, and checked the 28 stored embeddings. In every case the genus is
   White's number.
4. **Coverage.** A separate program confirmed that every pair (m, n) up to 120 falls
   under one of the sections, and that the starting drawings reach the first l with no
   rounding, from where the diamond sum takes over.
5. **The programs on this page.** [`generator/rotations.py`](generator/rotations.py)
   prints the embedding of any $`K_{l,m,n}`$ as the proof builds it, and
   [`generator/verify.py`](generator/verify.py) tests the steps of the proof on small
   cases; both are Astra's. [`checkers/run_checks.py`](checkers/run_checks.py) runs the
   two independent checkers on the generator's output. The saved runs cover every triple
   with n ≤ m ≤ 12 and l ≤ m + n + 3 and 100 random larger ones
   ([776 embeddings](checkers/output/run_checks.txt)), and every triple with n ≤ m ≤ 24
   and 300 random larger ones
   ([4,100 embeddings](checkers/output/run_checks_large.txt)); none failed.
6. **One case written out twice.** For two odd smaller parts there is a second,
   self-contained proof in [`both_odd/`](both_odd/), written from scratch after the
   review, with its own construction program and tests (3,966,799 checks, none failed).

**What this does not give.** For the cases not in Lean, the programs test
finitely many sizes; the statement for all sizes rests on the written proof, including its
passage from finitely many checked patterns to every m. Sizes with l far above m + n come from the diamond sum and were
tested only in samples. The proof was found and reviewed by AI models, the review by
models of one family, and the line-by-line reading was done by a single session. No
mathematician has read the proof. A written proof of this length can still hide a gap
after such a review.

To run the programs (Python 3, no packages needed; a C compiler is used if present):

```bash
cd conjectures/white_genus/generator
python3 rotations.py 10 9 4 > k.json      # one embedding, here of K_{10,9,4}
python3 rotations.py --test 45            # every n <= m <= 45 with l = m .. m+4
python3 verify.py                         # the steps of the proof on small cases
cd ../checkers
python3 run_checks.py                     # two independent checkers, under a minute
```

## Is it new?

**As a whole, no proof was found anywhere. Part by part, partly anticipated.** A good
part of the theorem was published first, and much of the rest was announced, without
proof, by the specialists.

The searches (11 and 12 December 2026, five in all, the last on the morning of 12
December) covered zbMATH Open and OpenAlex, with the lists of works citing the main
papers on the problem; arXiv; Crossref; MathOverflow; GitHub; Zenodo; the public
collections of machine-found proofs and the registries listed in
[docs/prior-art.md](../../docs/prior-art.md); and the pages of the authors who have
worked on the problem. Nobody was found to claim a proof of White's conjecture, and the
most recent papers restate it as open (Kurauskas 2017; Wan's survey, 2023; Pulgam and
Malavadkar, November 2026).

**Already in print.**

- *m + n even and l ≥ m + n.* M. N. Ellingham and C. Stephens, "The orientable genus of
  some joins of complete graphs with large edgeless graphs", Discrete Math. 309 (2009)
  1190–1198, Corollary 3.2: if G is a simple graph on an even number k of vertices and
  l ≥ k, then the graph obtained from G by adding l new vertices joined to all of G has
  the genus of $`K_{l,k}`$. With G = $`K_{m,n}`$ this is White's formula for every
  l ≥ m + n. The later papers on White's conjecture that we read do not draw this
  consequence, and our own first search missed it too. Read in the authors' preprint.
- *Families of pairs (m, n).* m = n; and for even m, n = m − 2 and n = m/2 (Stahl and
  White, 1976; Craft, 1991; Kawarabayashi, Stephens and Zha, 2004; Shao and Liu, 2010),
  as reported in Wan's survey and in the preprint of Ellingham, Stephens and Zha.
- *A part of size one.* $`K_{m,m,1}`$ for even m (Kurauskas, 2017) and for odd m (Lv and
  Chen, 2019); with the first item and Kurauskas's remarks this gives all of n = 1 for
  odd m and for m ≡ 2 (mod 4), and part of it when 4 divides m.
- *Special values of m + n.* When m + n is 2^p + 1 or 2^p + 2, or in one of two related
  families (27, 51, 77, 78, …), the formula is in print for l from about m + n on
  (Ellingham and Stephens 2009, Corollary 4.6; M. N. Ellingham and J. Z. Schroeder,
  J. Graph Theory 77 (2014), Corollaries 5.7 and 5.9; read in the authors' preprints).
- *Small or large cases.* m + n ≤ 6 (White); l ≤ 5 (Ellingham, Stephens and Zha, 2005);
  l large compared with m + n (Craft, known here only from later papers); genus at most
  2 (H. Su and G. Tang, Discrete Math. Algorithms Appl. 18 (2026), read by its abstract).

**New in print, as far as searched.** Everything else, which is most of the range
m ≤ l < m + n and, when m + n is odd, most of the range above it too:

- m > n ≥ 3 both odd, m ≤ l < m + n (smallest: $`K_{6,5,3}`$, $`K_{7,7,3}`$);
- m and n both even, m ≤ l < m + n, outside n = m, m − 2, m/2 (smallest: $`K_{6,6,2}`$);
- m even and n ≥ 3 odd, from l = m up (for example $`K_{6,4,3}`$), and a part of size
  one when 4 divides m, m ≥ 12 is not a power of 2 and l ≡ 2, 3 (mod 4);
- m odd and n even, from l = m up (smallest: $`K_{6,5,2}`$, $`K_{6,5,4}`$,
  $`K_{7,7,6}`$, $`K_{9,9,8}`$).

**Announced, but never published.** This matters, and a reader should weigh it.
Ellingham, Stephens and Zha wrote in the 2003 preprint of their paper on the
nonorientable genus that they could prove the orientable conjecture in eight of the
sixteen classes of (m, n) modulo 4: the four with m and n both even, (1, 1), (3, 3),
and (2, 1), (2, 3). A preprint of Ellingham and Stephens dated 3 September 2004 says,
about work with Zha: "We have results for all but very small n in five other cases:
(1, 1) for n ≥ 5, (0, 3) and (1, 3) for n ≥ 7, and (0, 1) and (3, 1) for n ≥ 9." No proof
of these announcements has appeared in the twenty-two years since; Kurauskas wrote in
2016 that "no proofs have appeared", and we found none on the authors' pages. So the
specialists very probably knew how to do a large part of what is proved here, by other
methods, and did not publish it.

**Never announced, as far as we found.** The classes with m odd and n even, and the
classes with 4 dividing m and n = 3 or 5.

**A citation that looks wrong.** Three texts (Kurauskas 2017; Wan's survey, 2023; Pulgam
and Malavadkar, 2026) say that White's conjecture was confirmed for three even parts by
Hartsfield and Ringel in 1990. We could not read that paper. Its title and its review in
zbMATH are about drawings in which every face has four sides, and for a complete
tripartite graph such a drawing has genus W + mn/4, which is more than White's formula
allows; and the list of proved cases in Ellingham, Stephens and Zha (2006, read in the
preprint of 2003) does not contain it. We therefore did not count three even parts as
known, and section 12 of `PROOF.md` proves that case directly. If the paper does prove
it, then that part of the two-even classes was known since 1990.

**Computed cases.** A table of the genus of 3,663 complete tripartite graphs, each
computed separately by a search program, was posted on
[A. Ulrigg's website](https://austinulrigg.com) on 9 and 10 December 2026. It contains
small graphs from the new ranges (for example $`K_{6,5,3}`$ and $`K_{6,6,2}`$), all
agreeing with White's formula, and gives no general construction for them.

**What could not be read.** Several hosts refuse the machines used here, so these texts
were seen only through abstracts, reviews and later papers that describe them:
Kawarabayashi, Stephens and Zha, "Orientable and nonorientable genera for some complete
tripartite graphs", SIAM J. Discrete Math. 18 (2004); Craft's thesis (1991) and paper
(1998) on the genus of joins; Stahl and White (1976); Hartsfield and Ringel's paper of
1990; White's thesis and book; the paper of Su and Tang (2026) beyond its abstract; and
the journal versions of the papers read in preprint. The later literature describes
them as covering the families listed above, and three papers from 2017 to 2026 list the
conjecture as open. But if one of these texts contains more than the later papers
report, the new part of this page is smaller. This is the stated doubt on the front
page.

## Files

| File | What it is |
|---|---|
| [`PROOF.md`](PROOF.md) | The written proof: GPT-6.3 Astra's text with the corrections of the review, which are listed at its end, together with the statements taken from the literature |
| [`generator/rotations.py`](generator/rotations.py) | Prints the embedding of $`K_{l,m,n}`$ that the proof builds, for any l ≥ m ≥ n ≥ 1, as one cyclic list of neighbours per vertex. With `--test N` it builds and traces every case up to m = N |
| [`generator/oddstart.py`](generator/oddstart.py), [`generator/sparse.py`](generator/sparse.py), [`generator/extendall.py`](generator/extendall.py) | The parts of the construction for sections 9 to 11 and for the diamond sums. They contain the tables the proof refers to |
| [`generator/seeds.json`](generator/seeds.json), [`generator/small_even.json`](generator/small_even.json) | The small embeddings the proof uses as data: three for two odd parts, 28 for odd m with n = 2, 4, 6 |
| [`generator/verify.py`](generator/verify.py) | Tests the steps of the proof on small cases |
| [`checkers/check_py.py`](checkers/check_py.py), [`checkers/check_c.c`](checkers/check_c.c) | Two independent verifiers of an embedding: the graph is exactly $`K_{l,m,n}`$, faces traced, genus computed. They share no code with each other or with the generator |
| [`checkers/run_checks.py`](checkers/run_checks.py) | Runs both verifiers on the generator's output over a range of sizes; [`checkers/output/`](checkers/output/) holds two saved runs |
| [`both_odd/`](both_odd/) | The first version of this page's proof: the case of two odd smaller parts, written out from scratch, with its own programs |
| [`Statement.lean`](Statement.lean), [`Proof.lean`](Proof.lean) and fifty-three other `.lean` files | The Lean statement and proof of the lower bound and of the cases with an odd smallest part (outside one family with n = 1); the files are listed under [how it was checked](#machine-check-of-the-lean-part) |
| [`lean_programs/base_lists.py`](lean_programs/base_lists.py), [`lean_programs/gap_model.py`](lean_programs/gap_model.py) | Programs written with Claude for the Lean proof: the first re-checks the lists used for n = 1, the second compares the Lean form of section 3 with the text's construction. Nothing in the Lean proof rests on them |
| `result.json` | The data behind this result's row on the front page |
