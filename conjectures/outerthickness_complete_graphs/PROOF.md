# Outerthickness of K_{4t-1}: every t except t - 1 a prime, twice a prime or a power of 2

**Kind: partial theorem.** The question is whether θ_o(K_{4t-1}) = t for every t ≥ 3 (see
[README.md](README.md)). This file proves it for every t ≥ 3 except those for which t - 1 is
a prime ≥ 23, twice a prime p with p ≥ 11, or a power of 2 ≥ 32 (the Corollary in section 0).
Those t stay open here; the smallest is t = 23 (K_91). They are out of reach of the method of
parts (3) and (4) of the Theorem (section 6). In particular the statement is proved for all t
with t - 1 odd and composite, and it is not proved for infinitely many t.

**Label: lean-partial.** A complete written proof with a test script (`verify.py`, standard
library only) and certificates (`certs/`). **Machine-checked (Lean):** the upper bounds of
part (2), of part (4) and of the Corollary for t - 1 ≥ 22. The Lean checker accepts `Claim`
of `Statement.lean`, which says: (A) for every j ≥ 1 the complete graph on 12j + 3 vertices
is the union of 3j + 1 graphs with circular drawings; (B) for all u ≥ 4, u ≠ 6, and all odd
d ≥ 5 the complete graph on 4ud + 3 vertices is the union of ud + 1 such graphs; (C) for
every m ≥ 22 that is not a prime, not twice a prime and not a power of 2 the complete graph
on 4m + 3 vertices is the union of m + 1 such graphs (statement sha256 `af2704eb204034c6`,
proof sha256 `2b365d647eaa8c9e`; the checker's output is on the
[result's page](README.md#how-it-was-checked)). (A) was compared with the source by a session
that did not write the Lean files; (B) and (C) were compared with this file by the author of
this file, who did not write the Lean files either; and the independent review of the whole
file compared (A), (B) and (C) with the source and with this file on its own and ran the
checker again. The Lean files were written by sessions that did not write this text; for (B) the file
`GenT.lean` proves the composition of Theorems G, E and A directly, not each theorem by
itself. **Written only:** the lower bound (a count of edges, section 0); the step from
circular drawings to outerplanar graphs (one line, in `Statement.lean`); part (1) for the
twelve values t - 1 ∈ {2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19} (certificates checked by
`verify.py`); and, as separate statements, Theorems B, D, E, F, G and the Remark of section
3d, which the machine-checked statements no longer depend on. Mathlib has no outerplanar
graphs.

**Standing doubt, to be repeated wherever this result is mentioned.** That the case
n ≡ 3 (mod 4) is open rests on arXiv:2601.05885 (Okada, Otachi, Volk, January 2026), which
says Guy and Nowakowski left it open in 1990, and on a problem that R. K. Guy, one of the two
1990 authors, posed in 2002: "show that the outerthickness of K_{4n-1} is n (provided
n ≠ 2)" (talk abstract, Third Combinatorics Day, Lethbridge, 28 November 2002). Neither 1990
paper could be read in full, and several later papers quote the full formula as proved. The
first two pages of the 1990 paper (Part I) can be read in the publisher's preview, and page
297 states the full formula as its Theorem 1: "The outerthickness of K_n is ⌈(n+1)/4⌉, except
that θ_o(K_7) = 3"; the pages with the argument for general n (299 and after) could not be
read, so this does not decide whether that proof covers n ≡ 3 (mod 4); arXiv:2601.05885
says that the second paper states that this case remains open. The first paragraph of Part I also says that
some of its results were obtained independently by L. S. Mel'nikov and presented at a
colloquium in Eger in 1981; no paper of his on outerthickness was found, and which results he
had is unknown. If Part I, the second 1990 paper or work of Mel'nikov contains a correct proof
of this case, everything below is a known result.

**Already in the literature:** the single case t = 4 (K_15 into 4 outerplanar graphs) was
found by computer in T. Poranen's thesis (Tampere, 2004, Tables 8.1 and 8.11). It is not new
here.

Status of this file: written on 5 December 2026 and corrected the same day after a first
review (ten points of wording, none of substance). Section 3b (Theorem C), the two growing
families and part (2) of the Theorem in its present form were added after that review; a
third pass of the same review covered them (correct; one wording correction to the
conventions of section 3b, applied). Section 3c (Theorem D, lifting), part (3) of the Theorem
and the four files `certs/strict_m*_nomid.json` were added after those three passes; section
3d (twisted solutions, Theorems E, F, G), part (4) of the Theorem, Proposition T, the
Corollary and the files `certs/twisted_*.json` and `certs/twfamily_*.json` were added in the
night of 5 to 6 December 2026. **Review of the whole file: an independent session, which had
written none of it, reviewed the whole file on 6 December 2026: verdict PASS, as a partial
theorem with the label lean-partial.** It read sections 3c and 3d and the proofs of section 4
line by line, checked every certificate with a checker of its own, searched again for earlier
proofs (none found) and compared the Lean statement with the source. Its findings were about
wording and records, none about a proof; they are applied in this version (among them
"twice a prime p with p ≥ 11", and one clause in the proof of Theorem G, which makes a step
explicit and changes nothing else). A separate search for earlier proofs of the statement of
the Corollary (6 December 2026) found none either. The upper bounds of part (4) and of the
Corollary (t - 1 ≥ 22) were machine-checked the same night (see the Label above); what still
rests on the written proof alone is listed there. Author and reviewers are all AI sessions;
no mathematician has read this file. In sections 0 to 6 below, references to working files
and review records that are not published with this page were reworded, and the labels
(\*), (\*\*) and (\*\*') are written so that they display on GitHub; nothing else differs
from the reviewed text.

## 0. Statement

θ_o(G), the outerthickness, is the least number of outerplanar graphs whose union is G.

> **Theorem.** (1) θ_o(K_{4t-1}) = t for every t with 3 ≤ t ≤ 22.
> (2) θ_o(K_{4t-1}) = t for every t ≥ 4 with t ≡ 1 (mod 3). In other words, for every j ≥ 1
> the complete graph on 12j + 3 vertices is the union of 3j + 1 outerplanar graphs, and it is
> not the union of fewer.
> (3) θ_o(K_{4t-1}) = t for every t with t - 1 = d·u, where d ≡ 1 (mod 4) and
> u ∈ {8, 10, 11, 13, 14, 16, 17, 19, 20}.
> (4) θ_o(K_{4t-1}) = t for every t with t - 1 = u·d, where d is odd, d ≥ 5, u ≥ 4 and
> u ≠ 6.
>
> **Corollary.** θ_o(K_{4t-1}) = t for every t ≥ 3 such that t - 1 is not a prime, not twice
> a prime and not a power of 2. Together with part (1): θ_o(K_{4t-1}) = t for every t ≥ 3,
> unless t - 1 is a prime ≥ 23, twice a prime p with p ≥ 11 (22, 26, 34, 38, ...), or a
> power of 2 ≥ 32.

(The Corollary follows from parts (1), (2) and (4); it is proved at the end of section 4.
Part (3) is contained in parts (1) and (4); it was written first, by another construction,
and is kept because it gives different decompositions. In part (4) the cases u = 6 and d = 3
are left out only because they are not needed: there 3 divides t - 1 and part (2) applies.
The first cases of part (4) that are in none of the other parts are t - 1 = 25, 28, 35, 44,
49, 52, 56, 68, 76, 77. Among the 399 values of t - 1 from 2 to 400, 283 are settled and 116
are open: 70 primes, 42 numbers 2p and 32, 64, 128, 256; this count was made with a few
lines of code that are not part of this page, and is not used anywhere.)

(The version of this file that was reviewed first had part (2) only for t - 1 divisible by 9,
12 or 15, by Theorem B. The all-even patterns of sizes 12, 15 and 18 are still in `certs/`;
they give second, different decompositions for those sizes.)

**Lower bound.** An outerplanar graph on n ≥ 2 vertices has at most 2n - 3 edges (Harary,
*Graph Theory*, 1969, Corollary 11.9; quoted in arXiv:2601.05885, Section 2). K_{4t-1} has
(4t-1)(2t-1) = 8t² - 6t + 1 edges, and t - 1 outerplanar graphs on 4t - 1 vertices hold at most
(t-1)(8t-5) = 8t² - 13t + 5 < 8t² - 6t + 1 edges. So θ_o(K_{4t-1}) ≥ t for all t ≥ 1.

**Upper bound.** The rest of this file constructs t outerplanar graphs with union K_{4t-1}.
Only one fact about outerplanarity is used, and it is the trivial direction of the usual
description: *if the vertices of a graph can be placed on a circle so that no two edges, drawn
as straight chords, cross, then the graph is outerplanar* (the drawing is a plane drawing with
every vertex on the outer face). Two chords {x, y} and {x', y'} *cross* if the four points are
distinct and x', y' lie in different arcs of the circle minus {x, y}. Chords with a common end
do not cross; a chord between two neighbouring points of the circle crosses nothing; two chords
whose ends lie in two arcs of the circle that share at most one point do not cross. We call a
placement without crossing chords a *circular drawing*.

Plan: m = t - 1. Section 1 recalls m edge-disjoint outerplanar graphs on Z_{4m}. They are
the construction that arXiv:2601.05885 describes (Lemma 1 and Figure 1) and takes from the
1990 paper of Guy and Nowakowski; they were reconstructed from there during this work, and the
independent review compared them with the TeX source of that paper: G_i is exactly its
"graph i". The 1990 paper itself could not be
read. The proof does not depend on the attribution: Lemma 1 below is proved in full. Section 2 adds three new vertices A, B, C
and one more graph, under conditions (S0)-(S4) ("strict solution"). Section 3 shows that a
strict solution with an evenness property can be blown up to all multiples of its size.
Section 3b shows how a strict solution with a "growth" structure gives strict solutions of
all sizes in an arithmetic progression. Section 3c shows that a strict solution of size u
gives one of size d·u for every d ≡ 1 (mod 4). Section 3d replaces the strict solution of
size u by a weaker object on Z_{4u} (a "twisted solution") that still gives strict solutions
of the sizes d·u, and carries the blow-up and the growing families over to these objects.
Section 4 gives the certificates.

## 1. The base graphs

Let m ≥ 1, n = 4m, and let the vertex set be Z_n = {0, ..., n-1} (arithmetic mod n). For
c ∈ Z_n let W_c = (w_0, w_1, ..., w_{m-1}) be the *zigzag* of c:

    w_{2j} = c + m + j,        w_{2j+1} = c + 2m - 1 - j.

So W_c = (c+m, c+2m-1, c+m+1, c+2m-2, ...). It lists each of the m vertices c+m, ..., c+2m-1
exactly once. For m = 1 this is clear (W_c = (c+1)). For m ≥ 2 the even places take the values
c+m, c+m+1, ..., c+m+⌊(m-1)/2⌋ in increasing order and the odd places take c+2m-1, c+2m-2, ...,
c+2m-1-⌊(m-2)/2⌋ in decreasing order; since ⌊(m-1)/2⌋ + ⌊(m-2)/2⌋ = m - 2, the smallest value of
the second run is c+m+⌊(m-1)/2⌋+1, so the two runs do not overlap, are contiguous, and together
have (⌊(m-1)/2⌋ + 1) + (⌊(m-2)/2⌋ + 1) = m values. The last entry is w_{m-1} = c + m + ⌊m/2⌋.

The *zigzag edges* of c are {w_k, w_{k+1}}, 0 ≤ k ≤ m - 2. Writing k + 1 = 2p + e with
e ∈ {0, 1}, the edge {w_k, w_{k+1}} is

    {c + m + p, c + 2m - p - e},        1 ≤ 2p + e ≤ m - 1,

(for k = 2j it is {c+m+j, c+2m-1-j}, so p = j, e = 1; for k = 2j+1 it is {c+2m-1-j, c+m+j+1},
so p = j+1, e = 0).

**Definition.** For i ∈ {0, ..., m-1} the graph G_i on Z_n has the *corners* i, i+m, i+2m,
i+3m and the following edges:
- for each corner c the *fan edges* {c, x} for all m vertices x of W_c;
- for each corner c the m - 1 zigzag edges of c;
- one *diagonal*: either {i, i+2m} or {i+m, i+3m}.

Its circular order O_i is: i, then W_i backwards without its first entry, then i+m, then
W_{i+m} backwards without its first entry, then i+2m, and so on. That is, the corner c is
followed by w_{m-1}, w_{m-2}, ..., w_1 (entries of W_c), and then by w_0 = c + m, the next
corner. Each vertex appears once, because the four zigzags partition Z_n.

**Lemma 1.** (a) O_i is a circular drawing of G_i (for either diagonal); so G_i is outerplanar.
(b) In O_i the two ends of every zigzag edge are neighbours, and so are c and c + m + ⌊m/2⌋ for
every corner c.
(c) If {l, r} is a zigzag edge of the corner c, then {c, l} and {c, r} are edges of G_i.
(d) For any choice of the diagonals, G_0, ..., G_{m-1} are pairwise edge-disjoint, and every
edge of K_n lies in one of them, except the m diameters {x, x+2m} that were not chosen as
diagonals. (The two diameters {i, i+2m}, {i+m, i+3m} form the *class* i; one of each class is
left over.)

*Proof.* (b) and (c) are read off the definition: consecutive entries of W_c are neighbours in
O_i, the last entry w_{m-1} = c + m + ⌊m/2⌋ follows c, and c is joined to all of W_c.

(a) Zigzag edges join neighbours, so they cross nothing. For a corner c let the closed arc
I_c consist of c, the entries of W_c, in the order above; it ends at the next corner c + m.
All fan edges of c have both ends in I_c, and they share the end c. The four arcs I_c cover the
circle and two of them share at most one point (a corner). So no two fan edges cross. The
diagonal joins two opposite corners, and each arc I_c lies in one of the two closed arcs
between them; so the diagonal crosses no fan edge.

(d) Give an edge {x, y} of K_n the *length* d ∈ {1, ..., 2m} with y - x ≡ ± d (mod n); if
d < 2m it has a unique *start* x with y = x + d. In G_0 the fan edge {c, c+m+j}, 0 ≤ j ≤ m-1,
has length m + j and start c ≡ 0 (mod m). The zigzag edge {c+m+p, c+2m-p-e} has length
d = m - 2p - e ∈ {1, ..., m-1} and start c + m + p ≡ p = ⌊(m-d)/2⌋ (mod m); each length
d ∈ {1, ..., m-1} comes from exactly one pair (p, e), namely 2p + e = m - d. These are all
edges of G_0 apart from the diagonal, and c runs over the four corners 0, m, 2m, 3m, that is,
over all four residues mod 4m that are ≡ 0 (mod m). Hence, for every d ∈ {1, ..., 2m-1}, G_0
contains exactly four edges of length d, and they are the four edges of length d whose start
is congruent mod m to s(d), where s(d) = 0 for d ≥ m and s(d) = ⌊(m-d)/2⌋ for d < m (for each
length and each residue mod m there are exactly four possible starts in Z_{4m}). So G_i, which is G_0
shifted by i, contains exactly the edges of length d with start ≡ s(d) + i (mod m). For
i = 0, ..., m-1 these sets are disjoint and exhaust the edges of length d. The edges of length
2m are the 2m diameters; G_i contains one diameter, of class i. ∎

## 2. Three more vertices and one more graph

Add three new vertices A, B, C (the *letters*). Fix m ≥ 2.

**Items.** An *item of class i* (0 ≤ i ≤ m-1) is one of the following; each has a *vertex set*
and an *edge* (a pair of vertices of Z_n):
- a *tripod* T(z; p, e) with z ≡ i (mod m), e ∈ {0, 1}, 1 ≤ 2p + e ≤ m - 1: vertex set
  {z, l, r} with l = z + m + p and r = z + 2m - p - e; edge {l, r};
- an *ear* P(b; p, e) with b ≡ i (mod m), e ∈ {0, 1}, 1 ≤ 2p + e ≤ m - 1: vertex set and edge
  {b + p, b + m - p - e};
- a *middle ear* M(z) with z ≡ i (mod m): vertex set and edge {z, z + m + ⌊m/2⌋}.

In each case z (or b - m, or z) is a corner of G_i. By Section 1 the edge of a tripod is a
zigzag edge of the corner z, the edge of an ear is a zigzag edge of the corner b - m, and by
Lemma 1(b) the two ends of the edge of any item of class i are neighbours in O_i.

**Strict solution of size m.** For every letter X and every class i an item ι(X, i) of class
i, and a set D of m diameters, one of each class, such that:

- **(S1)** for every i the edges of ι(A, i), ι(B, i), ι(C, i) are three different pairs;
- **(S2)** every vertex v of Z_n lies in the vertex sets of exactly two of the 3m items, and
  these two items belong to different letters; the third letter is called the *zone* of v;
- **(S3)** the two ends of the edge of every tripod have the same zone, and so have the two
  ends of every diameter in D;
- **(S4)** the graph R on Z_n whose edges are the edges of all tripods and the diameters in D
  (2m + m pairs if nothing repeats) has no repeated edge and is a linear forest: every
  component is a path (possibly a single vertex).

We refer to the shape conditions (one item of class i for every letter and class, with
parameters in the stated ranges, and one diameter of each class in D) as **(S0)**.

**Lemma 2 (inserting a vertex).** Let H be a graph with a circular drawing, u and v two
neighbouring points of the circle, and X a new point placed between them.
(a) Adding the vertex X and the edges Xu, Xv gives a circular drawing.
(b) If uv is an edge of H and z is a vertex with zu, zv ∈ E(H), then deleting uv and adding X
with the edges Xu, Xv, Xz gives a circular drawing.

*Proof.* Xu and Xv join neighbours, so they cross nothing. For (b), suppose an edge {x, y} of
H other than uv crosses {X, z}. Note z ∉ {u, v}. The points u and v lie in different arcs of
the circle minus {X, z}; say x lies in the arc of u and y in the arc of v. On the old circle
(without X) the cyclic order is then z, [x], u, v, [y], where x is u or lies strictly between z
and u, and y is v or lies strictly between v and z. If x ≠ u, the cyclic order z, x, u, y shows
that {x, y} crosses the edge {z, u} of H. If x = u, then y ≠ v, and the cyclic order u, v, y, z
shows that {u, y} crosses the edge {z, v} of H. Both contradict the circular drawing of H. ∎

**Lemma 3 (the last graph).** Let N_A, N_B, N_C be a partition of Z_n and R a linear forest on
Z_n each of whose edges has both ends in one of the three sets. Then the graph S on
Z_n ∪ {A, B, C} with the edges AB, BC, CA, all X v with v ∈ N_X, and the edges of R has a
circular drawing.

*Proof.* Each component of R lies in one of the three sets. Place on the circle: A, then the
components of R inside N_A one after the other, each as a path in its own order; then B and
the components inside N_B; then C and the components inside N_C. Edges of R join neighbours.
Sort the other edges by arc: AB and the edges A v (v ∈ N_A) have both ends in the closed arc
from A to B and share the end A; BC and the edges B v (v ∈ N_B) have both ends in the closed
arc from B to C and share the end B; CA and the edges C v (v ∈ N_C) have both ends in the
closed arc from C to A and share the end C. Edges in the same arc share an end, and two of
the three arcs share at most one point. So no two edges cross. ∎

**Theorem A.** If a strict solution of size m exists, then K_{4m+3} is the union of m + 1
(edge-disjoint) outerplanar graphs. Hence θ_o(K_{4t-1}) = t for t = m + 1.

*Proof.* For i = 0, ..., m-1 let G_i be the graph of Section 1 whose diagonal is the diameter
of class i that is **not** in D. Build H_i from G_i: for every letter X whose item ι(X, i) is a
tripod with vertex set {z, l, r}, delete the edge {l, r} and add the edges Xz, Xl, Xr; for every
letter whose item is an ear or middle ear with edge {u, v}, add Xu, Xv.

*H_i has a circular drawing.* Start from O_i (Lemma 1(a)) and treat the letters one at a time,
in any order. For a letter X put the point X between the two ends of the edge of ι(X, i).
These two ends are neighbours in O_i (Lemma 1(b)), and they are still neighbours when X is
treated, because by (S1) no other letter was put between the same two points. For an ear this
is Lemma 2(a). For a tripod with vertex set {z, l, r} it is Lemma 2(b) with u = l, v = r: the
edges lr, zl, zr belong to G_i by Lemma 1(c), and none of them was deleted before, since the
only edges ever deleted are edges of other tripods of class i, which are zigzag edges different
from lr by (S1), while zl, zr are fan edges. (Ears delete nothing, so the order is free.)

*The remaining edges.* Let S_0 consist of all edges of K_{4m+3} that lie in no H_i. An edge
between two vertices of Z_n lies in some G_i unless it is in D (Lemma 1(d) and the choice of
the diagonals), and it stays in H_i unless it is the edge of a tripod. An edge X v with v ∈ Z_n
lies in some H_i exactly if v is in the vertex set of an item of X; by (S2) this fails exactly
if X is the zone of v. So S_0 has the edges AB, BC, CA, the edges X v with zone(v) = X, and
the edges of R. By (S3), (S4) and Lemma 3 (with N_X the set of vertices of zone X) S_0 has a
circular drawing.

So H_0, ..., H_{m-1}, S_0 are m + 1 outerplanar graphs with union K_{4m+3}. (They are also
edge-disjoint: the G_i are, by (S2) an edge X v is added at most once, and S_0 is the rest.)
The lower bound was shown in Section 0. ∎

## 3. Blowing up

Call a strict solution of size q **all-even** if e = 0 in every tripod and ear, and, in case q
is odd, it has no middle ear.

**Theorem B.** If an all-even strict solution of size q exists, then for every w ≥ 1 there is
a strict solution of size qw. Hence θ_o(K_{4qw+3}) = qw + 1 for all w ≥ 1.

*Proof.* Let m = qw. For o ∈ {0, ..., w-1} let φ_o : Z_{4q} → Z_{4m}, φ_o(j) = jw + o (for
0 ≤ j < 4q). The maps φ_o are injective and their images (the *layers*) partition Z_{4m}.
Moreover φ_o(j + a) = φ_o(j) + aw (mod 4m) for all integers a.

For every item of the given solution, of class c, and every o, define an item of class cw + o
of size m: T(z; p, 0) gives T(zw + o; pw, 0); P(b; p, 0) gives P(bw + o; pw, 0); M(z) gives
M(zw + o); and a diameter {u, u+2q} in D gives {uw + o, uw + o + 2m}.

*These are items of the right shape.* 1 ≤ 2p ≤ q - 1 gives 1 ≤ 2pw ≤ qw - w ≤ m - 1. The
vertex set of T(zw + o; pw, 0) is {zw + o, zw + o + m + pw, zw + o + 2m - pw}, which is the
φ_o-image of {z, z + q + p, z + 2q - p}; in the same way the vertex set and the edge of each
new item is the φ_o-image of the vertex set and the edge of the old one (for a middle ear q is
even, so ⌊m/2⌋ = (q/2) w and z w + o + m + ⌊m/2⌋ = φ_o(z + q + q/2)). The classes: z ≡ c (mod q)
gives zw + o ≡ cw + o (mod m), and (c, o) ↦ cw + o is a bijection onto {0, ..., m-1}. So every
letter has exactly one item of each class, and the new diameters contain one of each class.

*(S1)-(S4).* The three items of class cw + o have the φ_o-images of the edges of the three
items of class c, which are different. A vertex v = jw + o lies in the vertex set of a new item
only if that item comes from an old item containing j and from the same o; so it lies in
exactly two, of different letters, and its zone is the zone of j. Then (S3) is inherited. The
new graph R is the disjoint union of the w graphs φ_o(R_old), each a copy of the linear forest
R_old on its own layer. ∎

## 3b. Growing families

In this section strict solutions may contain tripods and ears with e = 1, but no middle ear.

**Data.** A strict solution of size q without middle ears (the *base*), with its set D of
diameters; an integer s ≥ 1; a function g from Z_{4q} to the non-negative integers with
Σ_v g(v) = 4s; and for every tripod and every ear I of the base an integer γ(I) with
0 ≤ 2γ(I) ≤ s.

**Notation.** Represent Z_{4q} by 0, ..., 4q-1 and put Λ(v) = g(0) + ... + g(v-1) for
0 ≤ v ≤ 4q (so Λ(0) = 0, Λ(4q) = 4s). Extend g and Λ to all integers by g(v + 4q) = g(v) and
Λ(v + 4q) = Λ(v) + 4s; then Λ(v+1) - Λ(v) = g(v) for every integer v. In the conditions below
the vertices are integers: the corner z of a tripod, the base point b of an ear and the first
end u of a diameter are taken in {0, ..., 4q-1}; all other vertices (l and r of a tripod,
u = b + P and v of an ear, u + 2q of a diameter) are the integers given by the formulas, not
reduced mod 4q. (The restriction to {0, ..., 4q-1} is only a normalisation: adding 4q to z, b
or u changes none of the conditions.) For an item or a diameter I define its
*anchor* a(I), its *offset* λ(I) and its *growth* g(I):

| I | a(I) | λ(I) | g(I) |
|---|---|---|---|
| tripod T(z; P, e) | z | Λ(z) | g(z) |
| ear P(b; P, e), u = b + P | b | Λ(u) - γ(I) | g(u) |
| diameter {u, u + 2q} of D | u | Λ(u) | g(u) |

If I has class c (0 ≤ c < q), then a(I) = c + hq for an integer h; put μ(I) = λ(I) - hs.

**Conditions.**
- **(G1)** For every tripod I = T(z; P, e), with l = z + q + P and r = z + 2q - P - e:
  Λ(l) - Λ(z) = s + γ(I), Λ(r) - Λ(z) = 2s - γ(I), and g(l) = g(r) = g(z).
- **(G2)** For every ear I = P(b; P, e), with u = b + P and v = b + q - P - e:
  Λ(v) - Λ(u) = s - 2γ(I), and g(v) = g(u).
- **(G3)** For every diameter {u, u + 2q} of D: Λ(u + 2q) - Λ(u) = 2s, and g(u + 2q) = g(u).
- **(G4)** Let X be a letter, or X = D, and let I(0), ..., I(q-1) be the items of X (the
  diameters of D) of classes 0, ..., q-1. Then μ(I(c+1)) = μ(I(c)) + g(I(c)) for
  0 ≤ c ≤ q - 2, and μ(I(0)) = μ(I(q-1)) + g(I(q-1)) - s.

(For a diameter of D the two possible choices of u differ by 2q; by (G3) they give the same
g(I) and the same μ(I): a(I) grows by 2q, so h by 2, and λ(I) by 2s. Adding the q equations of
(G4) gives Σ_c g(I(c)) = s for each X.)

**Theorem C.** If such data satisfy (G1)-(G4), then for every k ≥ 0 there is a strict
solution of size q + ks. Hence θ_o(K_{4m+3}) = m + 1 for every m = q + ks, k ≥ 0.

*Proof.* Fix k ≥ 0 and put m = q + ks, N = 4m. For an integer v let π(v) = v + kΛ(v). Then
π(v + 4q) = π(v) + N and π(v+1) - π(v) = 1 + k g(v) ≥ 1. For 0 ≤ v < 4q let the *run* of v be
Run(v) = {π(v) + i : 0 ≤ i ≤ k g(v)}. The runs of 0, ..., 4q-1 are consecutive intervals of
integers that partition {0, ..., N-1}; we read them in Z_N, and for any integer v we let
Run(v) be the run of v mod 4q (as a subset of Z_N it is {π(v) + i : 0 ≤ i ≤ k g(v)} again).
So:

(\*) every vertex y of Z_N can be written as y = π(x) + i with 0 ≤ i ≤ k g(x), where x is
unique mod 4q and i is unique.

*The new items.* For every item or diameter I of the base and every i with 0 ≤ i ≤ k g(I):
- I = T(z; P, e) gives the tripod I_i = T(π(z) + i; P + kγ(I), e) of size m;
- I = P(b; P, e), u = b + P, gives the ear I_i = P(π(u) + i - P - kγ(I); P + kγ(I), e);
- I = {u, u + 2q} in D gives the diameter I_i = {π(u) + i, π(u) + i + 2m}.

*Shapes.* With p = P + kγ(I): 1 ≤ 2P + e ≤ 2p + e ≤ (q - 1) + ks = m - 1, because 2γ(I) ≤ s.

*Vertex sets.* **Claim:** the vertex set of I_i is {π(x) + i : x a vertex of I}, its edge is
the image of the edge of I under x ↦ π(x) + i, and π(x) + i lies in Run(x) for every vertex x
of I. Indeed, for a tripod write z' = π(z) + i; by (G1)

    z' + m + p      = z + q + P + k(Λ(z) + s + γ) + i          = l + kΛ(l) + i = π(l) + i,
    z' + 2m - p - e = z + 2q - P - e + k(Λ(z) + 2s - γ) + i    = r + kΛ(r) + i = π(r) + i,

and i ≤ k g(z) = k g(l) = k g(r). For an ear the two vertices are π(u) + i and, since
v - u = q - 2P - e and by (G2),

    π(u) + i + m - 2p - e = u + (q - 2P - e) + k(Λ(u) + s - 2γ) + i = v + kΛ(v) + i = π(v) + i,

and i ≤ k g(u) = k g(v). For a diameter, π(u) + i + 2m = π(u + 2q) + i by (G3), and
i ≤ k g(u) = k g(u + 2q).

*(S2).* Let y = π(x) + i as in (\*). If a new item J_j contains y, then by the Claim
y = π(x') + j for a vertex x' of J, with π(x') + j in Run(x'); by (\*) x' = x and j = i.
Conversely, if x is a vertex of a base item J, then i ≤ k g(x) = k g(J), so J_i exists and
contains y. So the new items containing y are exactly I_i and J_i, where I and J are the two
base items containing x; they belong to different letters, and the zone of y is the zone of x.

*(S0): one item of each class.* Let I be a tripod or an ear of the base, of class c, with
a(I) = c + hq. The corner of the tripod I_i is π(z) + i = a(I) + kλ(I) + i; the base point of
the ear I_i is π(u) + i - P - kγ(I) = (u - P) + k(Λ(u) - γ(I)) + i = a(I) + kλ(I) + i. Since
hq ≡ -hks (mod m),

    a(I) + kλ(I) + i  ≡  c + k(λ(I) - hs) + i  =  c + kμ(I) + i   (mod m).

So the classes of the new items I_0, ..., I_{k g(I)} are the residues mod m of the integers of
the interval J(I) = [c + kμ(I), c + kμ(I) + k g(I)]. Now fix a letter X and its base items
I(0), ..., I(q-1). By (G4), for c ≤ q - 2 the interval J(I(c+1)) begins at
c + 1 + kμ(I(c)) + k g(I(c)), which is one more than the end of J(I(c)). So the q intervals
follow each other without gap or overlap, and together they have Σ_c (1 + k g(I(c))) = q + ks
= m integers. So they form one interval of m consecutive integers, and every class mod m
occurs exactly once: X has exactly one new item of each class. The same computation with X = D
(the class of the new diameter I_i is π(u) + i = a(I) + kλ(I) + i mod m) shows that the new
diameters contain exactly one diameter of each class. Call their set D'.

*(S1).* The edge of a tripod or ear of class c is a zigzag edge of G_c (Section 2), and the
graphs G_c are edge-disjoint (Lemma 1(d)); so two tripods or ears with the same edge have the
same class. Suppose now that two new items I_i and J_j of different letters have the same edge.
By the Claim and (\*), i = j and I and J have the same edge; so I and J are base items of
different letters, of the same class, with the same edge. This contradicts (S1) for the base.

*(S3).* The ends of the edge of a new tripod I_i are π(l) + i and π(r) + i, whose zones are
those of l and r; these agree by (S3) for the base. The ends of a new diameter are π(u) + i and
π(u + 2q) + i, with the zones of u and u + 2q; these agree as well.

*(S4).* Let R be the graph of the base (tripod edges and D) and R' the new one (new tripod
edges and D'). By the Claim the edges of R' are the pairs {π(x) + i, π(x') + i} with {x, x'}
an edge of R and 0 ≤ i ≤ k g(x) = k g(x') (the two ends of an edge of R have the same growth
by (G1) and (G3)). By (\*) different pairs ({x, x'}, i) give different edges; since R has no
repeated edge, neither has R'. For a fixed i the vertices π(x) + i with k g(x) ≥ i and the
edges of R' with this i form a copy of the subgraph of R induced on {x : k g(x) ≥ i}. Since g
is constant along the edges of R, this vertex set is a union of components of R, so the copy is
a linear forest; and R' is the disjoint union of these copies for i = 0, 1, 2, .... So R' is a
linear forest.

So the new items and D' form a strict solution of size m, and Theorem A applies. ∎

(Theorem B with w = k + 1 is not a special case: there the size is multiplied. In Theorem C
the vertices with g = 0 stay single and the vertex v with g(v) = 1 becomes a run of k + 1
vertices.)

## 3c. Lifting

**Theorem D.** Let d ≥ 1 with d ≡ 1 (mod 4). If a strict solution of size u without middle
ears exists, then a strict solution of size d·u without middle ears exists. Hence
θ_o(K_{4du+3}) = du + 1.

*Proof.* Let m = du, and let π : Z_{4m} → Z_{4u} be reduction mod 4u. For x ∈ Z_{4m} the
*fibre* of π(x) is {x + 4ut : 0 ≤ t ≤ d - 1}, a set of d elements. Since d ≡ 1 (mod 4),
(d - 1)u is a multiple of 4u; hence

    m ≡ u (mod 4u)    and    2m ≡ 2u (mod 4u).                                  (**)

*The new items.* For an item I of the given solution write its anchor (z for a tripod, b for
an ear) as an integer a with 0 ≤ a < 4u. For t = 0, ..., d - 1 let I_t be the item of size m
of the same kind with the anchor a + 4ut and the same p and e. Its shape is allowed:
1 ≤ 2p + e ≤ u - 1 ≤ m - 1. The vertex set of the tripod of size m with anchor z' is
{z', z' + m + p, z' + 2m - p - e}; by (\*\*) π maps it to {z, z + u + p, z + 2u - p - e} with
z = π(z'), the vertex set of T(z; p, e) of size u. For an ear, {b' + p, b' + m - p - e} is
mapped to {b + p, b + u - p - e}. So π maps the vertex set of I_t onto the vertex set of I, and
the edge of I_t onto the edge of I. The vertices of I are different elements of Z_{4u} (their
differences are u + p, u - 2p - e and 2u - p - e, none a multiple of 4u), so π is a bijection
from the vertex set of I_t to that of I. Moreover the vertex set of I_t is the vertex set of
I_0 shifted by 4ut. So for a vertex v of I the vertices of I_0, ..., I_{d-1} above v are the d
elements of the fibre of v, each once:

(F) for every item I and every x ∈ Z_{4m}: if π(x) is a vertex of I, then x is a vertex of
exactly one of I_0, ..., I_{d-1}; otherwise of none.

*The new diameters.* For {a, a + 2u} ∈ D with 0 ≤ a < 2u take the d diameters
{a + 4ut, a + 4ut + 2m} of Z_{4m}, t = 0, ..., d - 1. By (\*\*) π maps each onto {a, a + 2u}, the
first ends run through the fibre of a and the second ends through the fibre of a + 2u.

*(S0).* The class of I_t is a + 4ut mod m. Let I, J be items of the same letter with anchors
a, a' and suppose I_t and J_{t'} have the same class: a + 4ut ≡ a' + 4ut' (mod du). Then
a ≡ a' (mod u), so I and J have the same class and I = J, a = a'. Then du divides 4u(t - t'),
so d divides 4(t - t'), and t = t' because d is odd and |t - t'| < d. So the du new items of a
letter have du different classes. The same argument, with the first ends a in place of the
anchors, shows that the du new diameters have du different classes.

*(S1).* A new item of class i comes from the item of the same letter of class i mod u. So
the three new items of class i come from the three items of one class of the given solution,
and their edges are mapped by π to the edges of those three items, which are different pairs.

*(S2), (S3).* By (F), x lies in the vertex set of a new item of the letter X exactly if π(x)
lies in the vertex set of an item of X of the given solution, and then in exactly one. So x
lies in exactly two new items, of different letters, and the zone of x is the zone of π(x).
The ends of a new tripod edge are mapped to the ends of a tripod edge, and the ends of a new
diameter to the ends of a diameter of D; so (S3) is inherited.

*(S4).* Let R be the graph of the given solution and R' the new one. Every one of the 3du
pairs of R' (2du tripod edges, du diameters) is mapped by π to an edge of R, and the pairs
above one edge f of R are the d shifts by 4ut of one pair f' = {x, y}.
No pair is repeated: two equal pairs lie above the same edge of R (R has no repeated edge), so
{x + 4us, y + 4us} = {x, y} for some s with 0 < s < d. Then x + 4us = y and y + 4us = x, so
8us ≡ 0 (mod 4du), that is, d divides 2s, which is impossible for odd d.
For x ∈ Z_{4m} and an edge f of R at π(x) exactly one pair above f contains x (by (F) for a
tripod edge, and by the remark on the fibres for a diameter). So the degree of x in R' is the
degree of π(x) in R, at most 2, and two different edges of R' at x lie above two different
edges of R at π(x).
R' has no cycle: a cycle x_0, x_1, ..., x_{k-1}, x_0 of R' (k ≥ 3) would be mapped to a closed
walk in R in which any two consecutive edges (also the last and the first) are different edges
of R. A forest has no such closed walk: at a vertex of the walk at the largest distance from
π(x_0) in its tree, the walk would arrive and leave by the same edge. So R' is a graph of
maximum degree at most 2 without cycles and without repeated edges, a linear forest.

No new item is a middle ear. Theorem A gives the last sentence. ∎

*Remark (not used).* With middle ears the same proof works when d ≡ 1 (mod 8): the vertex set
of M(z') of size m is {z', z' + m + ⌊m/2⌋}, and ⌊du/2⌋ - ⌊u/2⌋ = (d - 1)u/2 is a multiple of 4u
exactly if d ≡ 1 (mod 8). For d ≡ 5 (mod 8) it fails: the lift with d = 5 of
`certs/strict_m08.json`, which has a middle ear, violates (S2) (`verify.py` checks this).

## 3d. Twisted solutions

This section generalises sections 3, 3b and 3c. It was written after the three review passes;
the independent review of 6 December 2026 read it line by line.

A strict solution of size m = d·u that is invariant under the rotation x ↦ x + 4u is
determined by its image in Z_{4u}. That image is the following object; the point is that it
can be found for small u, and that it exists for sizes u for which no strict solution with the
same use is known.

**Definition.** Let u ≥ 1, ε ∈ {1, 3} and β ≥ 1 be integers. A *twisted solution of size u,
type ε and reach β* consists of
- for every letter X ∈ {A, B, C} and every class c ∈ Z_u one *item* of X of class c, which is
  either a *tripod* (z; p, e) or an *ear* (b; p, e); here z, resp. b, is an element of Z_{4u}
  with residue c mod u (the *anchor*), p ≥ 0 is an integer and e ∈ {0, 1}, with
  1 ≤ 2p + e ≤ βu - 1;
- a set D of u diameters {a, a + 2u} of Z_{4u}, one of every class (the class is a mod u).

The *vertices* of the tripod (z; p, e) are, in this order, z, z + εu + p and z + 2u - p - e
(in Z_{4u}); those of the ear (b; p, e) are b + p and b + εu - p - e. The *edge* of an item is
the pair of its last two vertices. The conditions are:
- **(T1)** no two items of different letters have the same edge;
- **(T2)** for every v ∈ Z_{4u} there are exactly two pairs (item, position) such that v is
  the vertex of the item at that position, and the two items belong to different letters;
  the letter that does not occur is the *zone* of v;
- **(T3)** the two ends of the edge of every tripod, and the two ends of every diameter of D,
  have the same zone;
- **(T4)** the 2u edges of the tripods and the u diameters of D are 3u different pairs (there
  are 2u tripods and u ears by (T2): 3·#tripods + 2·#ears = 8u), and the graph R they form on
  Z_{4u} is a linear forest.

By (T2) the vertices of an item are different elements of Z_{4u}. The solution is *all-even*
if e = 0 in every item.

*Remarks.* (i) A strict solution of size u without middle ears is the same thing as a twisted
solution of size u, type 1 and reach 1: the vertex sets and (S0), (S2), (S3), (S4) are the
same, and (S1) is (T1) by (ii).
(ii) *The edge of an item determines its class and its e.* If {x, y} is the edge of a tripod
(z; p, e), then x + y ≡ 2z + (ε + 2)u - e (mod 4u); for an ear (b; p, e),
x + y ≡ 2b + εu - e (mod 4u). In both cases x + y + e ≡ εu (mod 2), which determines e, and
then 2c ≡ x + y + e - εu (mod 2u) determines the class c mod u. So in (T1) two items with the
same edge automatically have the same class, as in (S1).

**Theorem E (lifting).** Let a twisted solution of size u, type ε and reach β be given, and
let d ≥ β be an integer with d ≡ ε (mod 4). Then there is a strict solution of size d·u without
middle ears. Hence θ_o(K_{4du+3}) = du + 1.

*Proof.* The proof of Theorem D, with the following changes. Let m = du and let
π : Z_{4m} → Z_{4u} be reduction mod 4u. Since d ≡ ε (mod 4), (d - ε)u is a multiple of 4u,
and since ε is odd, 2(ε - 1)u is one too; hence

    m ≡ εu (mod 4u)    and    2m ≡ 2u (mod 4u).                                 (**')

*The new items.* For an item I with anchor a (taken in {0, ..., 4u - 1}) and t = 0, ..., d - 1
let I_t be the item of size m (in the sense of section 2) of the same kind with anchor a + 4ut
and the same p and e. Its shape is allowed: 1 ≤ 2p + e ≤ βu - 1 ≤ du - 1 = m - 1. The vertices
of the tripod of size m with anchor z' are z', z' + m + p, z' + 2m - p - e; by (\*\*') π maps
them, position by position, to z, z + εu + p, z + 2u - p - e with z = π(z'), the vertices of
I. For an ear, b' + p and b' + m - p - e are mapped to b + p and b + εu - p - e. Moreover the
vertex of I_t at a given position is the vertex of I_0 at that position plus 4ut. So for every
item I and every position: the vertices of I_0, ..., I_{d-1} at that position are the d
elements of the fibre of the vertex of I at that position, each once. Hence

(F') for every x ∈ Z_{4m} the pairs (new item, position) with vertex x correspond one to one
to the pairs (item, position) with vertex π(x), an item I_t corresponding to I.

*The new diameters.* For {a, a + 2u} ∈ D with 0 ≤ a < 2u take the d diameters
{a + 4ut, a + 4ut + 2m} of Z_{4m}; by (\*\*') π maps each onto {a, a + 2u}, the first ends run
through the fibre of a and the second ends through the fibre of a + 2u.

*(S2), (S3).* By (F') and (T2) every x ∈ Z_{4m} is the vertex of exactly two pairs
(new item, position), and the two items belong to different letters. So the three vertices of
a new tripod and the two vertices of a new ear are different, every x lies in exactly two new
items, of different letters, and the zone of x is the zone of π(x). The ends of a new tripod
edge are mapped to the ends of a tripod edge and the ends of a new diameter to the ends of a
diameter of D, so (S3) follows from (T3).

*(S0).* As in the proof of Theorem D: if I_t and J_{t'} belong to the same letter and have the
same class mod m, then the anchors of I and J agree mod u, so I = J, and then d divides
4(t - t'), so t = t' since d is odd. The same holds for the diameters.

*(S1).* The three new items of a class i mod m come from the three items of the class i mod u,
and π maps their edges onto the edges of these, which are different by (T1).

*(S4).* Word for word as in the proof of Theorem D, with (T4) in place of (S4) for the given
solution and (F') in place of (F): no pair is repeated because d is odd; the degree of x in the
new graph R' is the degree of π(x) in R; a cycle of R' would give a closed walk in the forest R
with any two consecutive edges different. ∎

For ε = 1 and β = 1 this is Theorem D.

**Theorem F (stretching).** If an all-even twisted solution of size u, type ε and reach β
exists, then for every w ≥ 1 there is an all-even twisted solution of size uw, of the same type
and reach.

*Proof.* For i = 0, ..., w - 1 let φ_i : Z_{4u} → Z_{4uw}, φ_i(x) = wx + i (well defined). The
sets φ_i(Z_{4u}) partition Z_{4uw}: every y is φ_i(x) for exactly one pair (x, i). For an item
I = (a; p, 0) and each i let I_i = (wa + i; wp, 0), of the same kind and letter, of size uw;
then 1 ≤ 2wp ≤ w(βu - 1) ≤ βuw - 1. The vertices of the tripod I_i are wz + i,
wz + i + εuw + wp = φ_i(z + εu + p) and wz + i + 2uw - wp = φ_i(z + 2u - p); those of the ear
I_i are wb + i + wp = φ_i(b + p) and wb + i + εuw - wp = φ_i(b + εu - p). So the vertex of I_i
at each position is φ_i of the vertex of I at that position. For {a, a + 2u} ∈ D take the
diameters {wa + i, wa + i + 2uw} = φ_i({a, a + 2u}).
The class of I_i is wc + i mod uw, where c is the class of I, and (c, i) ↦ wc + i is a
bijection from Z_u × {0, ..., w - 1} to Z_{uw}; so every letter has one new item of every
class, and D gives one new diameter of every class. A vertex y = φ_i(x) is the vertex of J_j
at some position exactly if j = i and x is the vertex of J at that position. So (T2) holds
with the zone of φ_i(x) equal to the zone of x, (T3) follows, and (T1) holds because φ_i is
injective and J_j, J'_{j'} can share an edge only if j = j'. The new graph R' is the disjoint
union of the w copies φ_i(R) of R, on disjoint vertex sets; so its 3uw pairs are different and
it is a linear forest. ∎

(Theorem B is the case ε = 1, β = 1 of Theorem F.)

**Growing twisted families.** *Data:* a twisted solution of size q, type ε and reach β (the
*base*) with its set D; an integer s ≥ 1; a function g from Z_{4q} to the non-negative
integers with Σ_v g(v) = 4s; and for every item I an integer γ(I) with 0 ≤ 2γ(I) ≤ βs.
*Notation:* Λ, the anchor a(I), the offset λ(I), the growth g(I) and μ(I) exactly as in
section 3b (with the same convention that the anchor is taken in {0, ..., 4q - 1} and the
other vertices are the integers given by the formulas of the Definition above).
*Conditions:*
- **(G1')** for every tripod I = (z; P, e), with l = z + εq + P and r = z + 2q - P - e:
  Λ(l) - Λ(z) = εs + γ(I), Λ(r) - Λ(z) = 2s - γ(I), and g(l) = g(r) = g(z);
- **(G2')** for every ear I = (b; P, e), with x = b + P and y = b + εq - P - e:
  Λ(y) - Λ(x) = εs - 2γ(I), and g(y) = g(x);
- **(G3)** and **(G4)** as in section 3b.

**Theorem G.** If such data satisfy (G1'), (G2'), (G3), (G4), then for every k ≥ 0 there is a
twisted solution of size q + ks, of type ε and reach β.

*Proof.* The proof of Theorem C with the following changes. Fix k ≥ 0, put m = q + ks, N = 4m,
π(v) = v + kΛ(v), and define the runs as there; statement (\*) holds unchanged.
*The new items:* for 0 ≤ i ≤ k g(I), the tripod I = (z; P, e) gives the tripod
I_i = (π(z) + i; P + kγ(I), e) of size m, and the ear I = (b; P, e), x = b + P, gives the ear
I_i = (π(x) + i - P - kγ(I); P + kγ(I), e); a diameter {a, a + 2q} gives
{π(a) + i, π(a) + i + 2m}.
*Shapes:* with p = P + kγ(I), 1 ≤ 2P + e ≤ 2p + e ≤ (βq - 1) + kβs = βm - 1.
*Claim (as in Theorem C):* the vertex of I_i at each position is π(v) + i, where v is the
vertex of I at that position (an integer), and π(v) + i lies in Run(v). For a tripod, with
z' = π(z) + i, by (G1'):

    z' + εm + p     = z + εq + P + k(Λ(z) + εs + γ) + i        = l + kΛ(l) + i = π(l) + i,
    z' + 2m - p - e = z + 2q - P - e + k(Λ(z) + 2s - γ) + i    = r + kΛ(r) + i = π(r) + i,

and i ≤ k g(z) = k g(l) = k g(r). For an ear the first vertex is π(x) + i, and the second is,
since y - x = εq - 2P - e and by (G2'),

    π(x) + i + εm - 2p - e = x + (εq - 2P - e) + k(Λ(x) + εs - 2γ) + i = y + kΛ(y) + i = π(y) + i,

and i ≤ k g(x) = k g(y). Diameters as in Theorem C.
*(T2), (T3), (T4) and the classes* follow from the Claim and (\*) exactly as (S2), (S3), (S4)
and (S0) do in the proof of Theorem C, the (S2) step being read for pairs (item, position)
instead of items, since (T2) counts such pairs and the Claim is stated position by position
(those four steps use nothing else about the items,
except, in the step on the classes, that the anchor of I_i is a(I) + kλ(I) + i; this holds
here by the same computation, because hq ≡ -hks (mod m)).
*(T1):* suppose two new items I_i and J_j of different letters have the same edge. By the
Claim and (\*), i = j and the base items I and J have the same edge. They are items of
different letters, which contradicts (T1) for the base. ∎

(Theorem C is the case ε = 1, β = 1 of Theorem G. Theorem F is not a special case of
Theorem G, as Theorem B is not one of Theorem C.)

**Corollary.** (a) A twisted solution of size u, type ε and reach β gives
θ_o(K_{4du+3}) = du + 1 for every d ≥ β with d ≡ ε (mod 4).
(b) An all-even one gives θ_o(K_{4duw+3}) = duw + 1 for every w ≥ 1 and every such d.
(c) Data as in Theorem G give θ_o(K_{4d(q+ks)+3}) = d(q + ks) + 1 for every k ≥ 0 and every
such d.

**Remark (a second proof of (c), by Theorems E and C only).** Let data as in Theorem G be
given, and let d ≥ β with d ≡ ε (mod 4). *The lifted data:* the base is the lift of the
twisted base by d (proof of Theorem E: every item I is repeated at the anchors a(I) + 4qt,
t = 0, ..., d - 1, with the same P and e; D is lifted in the same way); every copy of I gets
the number γ(I); g is the same function, read on Z_{4dq} (it has period 4q, and its sum is
4ds). *Claim: these are data for Theorem C with base size q' = dq and step s' = ds, and they
satisfy (G1)-(G4).* So Theorem C gives strict solutions of the sizes dq + k·ds = d(q + ks).
*Proof.* The base is a strict solution of size dq without middle ears by Theorem E, and
0 ≤ 2γ ≤ βs ≤ ds. The function Λ of the lifted data is the function Λ of the given data,
because Λ(v + 4q) = Λ(v) + 4s; in particular Λ(v + jq) = Λ(v) + js whenever 4 divides j. Now
d - ε and 2(d - 1) are multiples of 4. For a copy of a tripod I = (z; P, e) with corner
z' = z + 4qt: l' = z' + dq + P = (z' + εq + P) + (d - ε)q, so by (G1')
Λ(l') - Λ(z') = εs + γ + (d - ε)s = s' + γ; r' = z' + 2dq - P - e = (z' + 2q - P - e) +
2(d - 1)q, so Λ(r') - Λ(z') = 2s - γ + 2(d - 1)s = 2s' - γ; and g(l') = g(r') = g(z') by
periodicity. This is (G1). (G2) and (G3) follow in the same way from (G2') and (G3).
For (G4): let I be an item of X of class c (mod q) with anchor a = c + hq, and let I' be its
copy with anchor a' = a + 4qt = c + (h + 4t)q. Write h + 4t = j + d·h' with 0 ≤ j < d. Then I'
has class c' = c + jq (mod dq) and a' = c' + h'·dq, so μ(I') = λ(I') - h's' =
λ(I) + 4ts - h'ds = μ(I) + (h + 4t - dh')s = μ(I) + js, and g(I') = g(I). As t runs through
0, ..., d - 1, j runs through all residues mod d (4 is prime to d), so the items of X of the
lifted base are these I', one for every c' = c + jq. For c ≤ q - 2 the classes c' and c' + 1
have the same j, and (G4) for the given data gives μ(I'(c'+1)) = μ(I'(c')) + g(I'(c')). For
c = q - 1 and j ≤ d - 2 the next class is jq + q = 0 + (j+1)q, and
μ(I(0)) + (j+1)s = μ(I(q-1)) + g(I(q-1)) - s + (j+1)s = μ(I'(c')) + g(I'(c')). For the last
class, c = q - 1 and j = d - 1: μ(I'(0)) = μ(I(0)) = μ(I(q-1)) + g(I(q-1)) - s =
μ(I'(dq-1)) - (d-1)s + g - s = μ(I'(dq-1)) + g - s'. ∎
(The Remark is not used in the proof of the Theorem. It shows that part (4) can be derived
without Theorem G. `verify.py` checks the Claim for every family on file. The machine check
of part (4) did not take this route in the end: `GenT.lean` builds the lifted member of the
family directly.)

## 4. Certificates and the proof of the Theorem

**The strict solution of size 9** (all-even; file `certs/pattern_q9.json`). n = 36. It is
invariant under x ↦ x + 12 together with A → B → C → A.

| class | A | B | C | diameter in D |
|---|---|---|---|---|
| 0 | T(18;4,0) = {18, 31, 32} | P(18;3,0) = {21, 24} | T(27;4,0) = {27, 4, 5} | {0, 18} |
| 1 | T(10;3,0) = {10, 22, 25} | P(19;1,0) = {20, 27} | T(1;1,0) = {1, 11, 18} | {1, 19} |
| 2 | T(11;1,0) = {11, 21, 28} | P(11;1,0) = {12, 19} | T(2;3,0) = {2, 14, 17} | {2, 20} |
| 3 | T(3;4,0) = {3, 16, 17} | T(30;4,0) = {30, 7, 8} | P(30;3,0) = {33, 0} | {12, 30} |
| 4 | T(13;1,0) = {13, 23, 30} | T(22;3,0) = {22, 34, 1} | P(31;1,0) = {32, 3} | {13, 31} |
| 5 | T(14;3,0) = {14, 26, 29} | T(23;1,0) = {23, 33, 4} | P(23;1,0) = {24, 31} | {14, 32} |
| 6 | P(6;3,0) = {9, 12} | T(15;4,0) = {15, 28, 29} | T(6;4,0) = {6, 19, 20} | {6, 24} |
| 7 | P(7;1,0) = {8, 15} | T(25;1,0) = {25, 35, 6} | T(34;3,0) = {34, 10, 13} | {7, 25} |
| 8 | P(35;1,0) = {0, 7} | T(26;3,0) = {26, 2, 5} | T(35;1,0) = {35, 9, 16} | {8, 26} |

(In a tripod the first vertex is z and the other two form its edge.) Checks, all by
inspection of the table:
- (S1): in each row the three edges are different.
- (S2): the vertex sets in column A are disjoint and their union is the complement of
  N_A = {1, 2, 4, 5, 6, 19, 20, 24, 27, 33, 34, 35}; column B gives
  N_B = {0, 3, 9, 10, 11, 13, 14, 16, 17, 18, 31, 32} and column C gives
  N_C = {7, 8, 12, 15, 21, 22, 23, 25, 26, 28, 29, 30}. These three sets partition Z_36, so
  every vertex is in exactly two items, of different letters. The zones of 0, 1, ..., 35 read
  BAABAAACC BBBCBBCBB BAACCCACC ACCCBBAAA.
- (S3), (S4): the 18 tripod edges and 9 diameters form the following paths, each inside one
  zone, together with the isolated vertices 27, 3, 15:
  in N_A: 24 - 6 - 35 and 33 - 4 - 5 - 2 - 20 - 19 - 1 - 34;
  in N_B: 0 - 18 - 11 and 9 - 16 - 17 - 14 - 32 - 31 - 13 - 10;
  in N_C: 12 - 30 - 23 and 21 - 28 - 29 - 26 - 8 - 7 - 25 - 22.
  (27 = 3·2 + 3·7 edges.)

All-even strict solutions of sizes 12, 15 and 18 are in `certs/pattern_q12.json`,
`pattern_q15.json`, `pattern_q18.json` (too long to print; conditions (S0)-(S4) are checked by
`verify.py`, function `strict`).

**Two growing families** (files `certs/family_q21_s9.json` and `certs/family_q24_s9.json`).
Each file gives data for Theorem C with s = 9: a strict solution of size q = 21, resp. q = 24,
without middle ears (items written [kind, z or b, P, e, γ]), its set D, and the function g
(values 0 and 1; 36 vertices have g = 1). Both are invariant under x ↦ x + 4q/3 together with
A → B → C → A. They are too long to print; the conditions (S0)-(S4) for the base and
(G1)-(G4) are finite conditions on 3q items, q diameters and 4q values, and `verify.py`
(function `family_check`) checks them with integer arithmetic. By Theorem C there are strict
solutions of all sizes 21 + 9k and 24 + 9k, k ≥ 0.

*Proof of the Theorem, part (2).* Let m = t - 1 be a multiple of 3, m ≥ 3. If m ≡ 0 (mod 9),
then m = 9w: Theorem B with the solution of size 9. If m ≡ 3 (mod 9), then m = 3, m = 12, or
m = 21 + 9k with k ≥ 0: the strict solutions `strict_m03.json`, `strict_m12.json`, and
Theorem C with the first family. If m ≡ 6 (mod 9), then m = 6, m = 15, or m = 24 + 9k with
k ≥ 0: `strict_m06.json`, `strict_m15.json`, and Theorem C with the second family. In every
case there is a strict solution of size m, and Theorem A gives θ_o(K_{4t-1}) = t. ∎

*Proof of part (3).* For each u ∈ {8, 10, 11, 13, 14, 16, 17, 19, 20} there is a strict
solution of size u without middle ears: `certs/strict_m08_nomid.json`,
`strict_m10_nomid.json`, `strict_m11.json`, `strict_m13_nomid.json`, `strict_m14_nomid.json`,
`strict_m16.json`, `strict_m17.json`, `strict_m19.json`, `strict_m20.json` (checked by
`verify.py`, function `strict`; the script also checks that these files contain no middle
ear). Theorem D gives a strict solution of size d·u, and Theorem A the rest. ∎

**Twisted solutions and twisted families** (section 3d; files `certs/twisted_uNN_eE.json`
and `certs/twfamily_qNN_sS_eE.json`). A file `twisted_*` gives u, the type ε ("eps"), the
reach β ("beta"), the items of A, B, C as [kind, anchor, p, e] and the set D; a file
`twfamily_*` gives data for Theorem G with s = 4 or s = 5 (q, s, ε, β, the items as
[kind, anchor, P, e, γ], D, and g with values 0 and 1). `verify.py` checks the Definition of
section 3d (function `twisted`) and the hypotheses of Theorem G (function `tw_family_check`).
The files (the last column says whether the proof of part (4) uses the file):

| file | size | type | reach | all-even | used |
|---|---|---|---|---|---|
| `twisted_u04_e1.json`, `twisted_u04_e3.json` | 4 | 1, 3 | 5, 7 | yes | yes |
| `twisted_u05_e1.json`, `twisted_u05_e3.json` | 5 | 1, 3 | 5, 3 | yes | yes |
| `twisted_u07_e1.json`, `twisted_u07_e3.json` | 7 | 1, 3 | 5, 3 | yes | type 3 only |
| `twisted_u11_e1.json`, `twisted_u11_e3.json` | 11 | 1, 3 | 5, 7 | yes | no |
| `twisted_u13_e1.json`, `twisted_u13_e3.json` | 13 | 1, 3 | 5, 7 | yes | no |
| `twisted_u19_e3.json` | 19 | 3 | 7 | yes | no |
| `twfamily_q07_s4_e1.json` | 7 + 4k | 1 | 5 | no | yes |
| `twfamily_q08_s4_e1.json`, `twfamily_q08_s4_e3.json` | 8 + 4k | 1, 3 | 4, 7 | no | no |
| `twfamily_q09_s4_e1.json`, `twfamily_q09_s4_e3.json` | 9 + 4k | 1, 3 | 5, 7 | no | yes |
| `twfamily_q10_s4_e1.json`, `twfamily_q10_s4_e3.json` | 10 + 4k | 1, 3 | 5, 7 | no | yes |
| `twfamily_q11_s4_e3.json` | 11 + 4k | 3 | 7 | no | yes |
| `twfamily_q09_s5_e3.json` | 9 + 5k | 3 | 7 | no | no |

(The files that are not used give further decompositions for some sizes. The two families of
the sizes 8 + 4k have g = 0101...01; together with the solutions of size 4 they could replace
Theorem F in the proof of Proposition T. In the families of the sizes 8 + 4k, 10 + 4k and
11 + 4k the function g satisfies g(x + 2q) = g(x); in the others it does not. Nothing in the
proofs depends on this.)

**Proposition T.** For every u ≥ 4 with u ≠ 6 and for each ε ∈ {1, 3} there is a twisted
solution of size u and type ε whose reach is at most 5 if ε = 1 and at most 7 if ε = 3.

*Proof.* By the residue of u modulo 4; the reaches are those of the table, and Theorems F and
G do not change the reach.
u ≡ 0: stretch (Theorem F) the all-even solution of size 4 and type ε by w = u/4.
u ≡ 1: u = 5 is in the table, for both types. Otherwise u = 9 + 4k with k ≥ 0: Theorem G
with the family of the sizes 9 + 4k and type ε.
u ≡ 2: u ≠ 6, so u = 10 + 4k with k ≥ 0: Theorem G with the family of the sizes 10 + 4k and
type ε.
u ≡ 3: u = 7 + 4k with k ≥ 0. For ε = 1: Theorem G with the family of the sizes 7 + 4k. For
ε = 3: the solution of size 7 and type 3 of the table if k = 0, and Theorem G with the family
of the sizes 11 + 4k if k ≥ 1. ∎

*Proof of part (4).* Let t - 1 = u·d with d odd, d ≥ 5, u ≥ 4, u ≠ 6, and let ε ∈ {1, 3} be
the residue of d modulo 4. If ε = 3, then d ≥ 7. So Proposition T gives a twisted solution of
size u, type ε and reach at most d. Theorem E gives a strict solution of size u·d = t - 1,
and Theorem A gives θ_o(K_{4t-1}) = t. ∎

*Proof of the Corollary.* Let m = t - 1 ≥ 2 be not a prime, not twice a prime and not a power
of 2. If m ≤ 21, part (1) applies, and if 3 divides m, part (2) applies. Let m ≥ 22 and
3 ∤ m, and write m = 2^a·v with v odd. Then v > 1, because m is not a power of 2, and every
prime factor of v is at least 5.
If a ≥ 2: part (4) with u = 2^a and d = v.
If a ≤ 1: v is not a prime, because m is neither a prime nor twice a prime. Let x be the least
prime factor of v; then 5 ≤ x ≤ v/x. Part (4) applies with d = x and u = 2^a·v/x: for a = 0,
u = v/x is odd and at least 5, and for a = 1, u = 2v/x ≥ 10; so u ≥ 4 and u ≠ 6.
The second sentence of the Corollary: the values t - 1 ≤ 21 are in part (1), and the primes
below 23, the numbers 2p below 22 and the powers of 2 below 32 are all at most 21. ∎

*Proof of part (1).* t - 1 = m ∈ {3, 6} or 8 ≤ m ≤ 21: strict solutions (not all-even in
general) are in `certs/strict_mNN.json` (the file for m = 24 is a further example; the files
for m = 16, 17, 19 and 20, that is K_67, K_71, K_79 and K_83, were added after the reviews;
they are checked by `verify.py` and by the independent review's own checker like the others); apply
Theorem A.
t = 3, 5, 6, 8 (n = 11, 19, 23, 31), where no strict solution was found: the files
`certs/explicit_nNN.json` list t graphs with union K_n, each with a circular order;
`verify.py` (function `check_explicit`) checks that no two chords cross and that every edge
of K_n is present. (Only the union matters: a subgraph of an outerplanar graph is
outerplanar. In fact the listed graphs are also edge-disjoint.) ∎

## 5. The test script

`python3 verify.py` (about a minute and a half, no packages) does the following, using only
the definitions of this file:
- Lemma 1 for m = 1, ..., 30, for both diagonals of every G_i: in the circular order of the
  proof no two chords cross (two implementations of the crossing test), the graphs are
  edge-disjoint, and exactly the m unchosen diameters are missing;
- the four explicit decompositions;
- every `strict_m*.json`: conditions (S0)-(S4), then the m + 1 graphs of Theorem A are built
  with the circular orders of the proofs of Lemmas 1-3 and Theorem A, and it is checked that
  no two chords cross, that the graphs are edge-disjoint and that every edge of K_{4m+3} is
  present;
- lifts (Theorem D): for every `strict_m*.json` of size u and d ∈ {5, 9, 13, 17} with
  4du + 3 ≤ 450 (only d = 9, 17 if the file has a middle ear) the lift is built as in the proof
  of Theorem D and gets the same full check ((S0)-(S4) and the du + 1 graphs); the nine files
  named in the proof of part (3) are checked to have no middle ear;
- every `twisted_*.json`: the Definition of section 3d with the stated type and reach; the
  lifts of Theorem E for the four smallest admissible d, each with (S0)-(S4), and with the
  full check of the du + 1 graphs as long as there are at most 500 vertices; for the all-even
  files also the stretched solutions of Theorem F for w = 2, 3 (again the Definition, and
  their lifts for the two smallest d);
- every `twfamily_*.json`: the hypotheses of Theorem G; the members k = 0, ..., 5 built as in
  its proof (the Definition), and their lifts for the two smallest admissible d ((S0)-(S4),
  and the full check up to 500 vertices); also the Remark of section 3d for the smallest
  admissible d: the lifted data satisfy the hypotheses of Theorem C, and its members
  k = 0, 1, 2 are strict solutions;
- Proposition T and part (4), as in their proofs: for every u from 4 to 150 except 6 and both
  types the twisted solution named in the proof of Proposition T is built, the Definition and
  the bound on the reach are checked, and its lift by d = 5 (type 1) or d = 7 (type 3) is
  checked to be a strict solution (with the full check up to 500 vertices);
- the Corollary, as in its proof: for each of the 487 values m = t - 1 from 22 to 1200 that
  are not a prime, twice a prime, a power of 2 or a multiple of 3, the numbers u and d of the
  proof are computed, the strict solution of size m is built and (S0)-(S4) are checked (the
  full check of the m + 1 graphs for the first 31 of them, up to 500 vertices);
- every `pattern_q*.json`: all-even, (S0)-(S4), and the same full check for the blow-ups
  w = 1, 2, ... up to more than 400 vertices (K_435 for q = 9);
- every `family_q*_s*.json`: the hypotheses of Theorem C ((S0)-(S4) for the base, (G1)-(G4)),
  then the strict solutions of the proof of Theorem C for k = 0, 1, 2, ... up to more than 400
  vertices, each with (S0)-(S4) and the same full check of the m + 1 graphs.

`verify.py` trusts the circular orders of the proof. The checker of an independent review
(not part of this page) was written from the text of this file alone; it tests
outerplanarity without those orders (the graph plus an apex vertex is planar, networkx) and
accepts the same certificates, and the blow-ups it ran (w ≤ 5 for q = 9, w ≤ 3 for
q = 12, 15, 18; `verify.py` goes further, up to K_435). A third checker, written before this file
(not part of this page), uses the author's
reconstruction of the base graphs and the same apex test. For the two families of Theorem C
the independent review's checker checks the base,
(G1)-(G4) and the members k = 0, ..., 8 with the apex test; the third checker
accepts the same members; `verify.py` goes further.

## 6. What is not proved, and how the solutions were found

- Open after this file: exactly the t with t - 1 a prime from 23 on, twice a prime p with
  p ≥ 11 (22, 26, 34, 38, ...), or a power of 2 from 32 on. The smallest is t = 23 (K_91). These are
  infinitely many t, and among the first values they are not few: 116 of the 399 values
  t - 1 ≤ 400 (by a script that is not part of this page).
- *Why primes, twice a prime and powers of 2 are out of reach of sections 3c and 3d.* The
  solver reports that there is no twisted solution of size 1 or of size 2, of either type and
  with any reach, even without condition (T1) (by a search script that is not part of this page). A
  strict solution of size m without middle ears that is invariant under a rotation
  x ↦ x + 4m/d (d > 1 odd, letters fixed) gives a twisted solution of size m/d; so no strict
  solution without middle ears of size p or 2p (p an odd prime) has such a symmetry, and a
  size 2^k has no odd d at all. These statements rest on the solver and are not used in the
  Theorem.
- The solutions were found by a SAT solver (scripts not part of this page); the proof does not depend on
  how they were found.
- There is no strict solution for m ≤ 2, and none was found for m = 4, 5, 7 (m = 4: the solver
  proves there is none; m = 5, 7 not decided). There is no all-even strict solution of size
  q ≤ 6. These facts are not used.
- The search for a recipe for all t is described in working notes that are not part of this page. Growing
  families (Theorem C) are the first mechanism that changes the residue of t - 1; the two
  strict ones found have the three-fold symmetry, which forces 3 | t - 1. No strict family
  without that symmetry was found. The twisted families of section 3d
  take their place for composite sizes. For the open sizes a strict solution without middle
  ears has no rotation symmetry of the kind used here (second point of this list; that rests
  on the solver), so they need a new idea: a strict family with no symmetry at all, or a
  construction that is not built from strict solutions.
