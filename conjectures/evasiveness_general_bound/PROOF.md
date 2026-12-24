# Every nontrivial monotone graph property needs (3/8 − o(1)) n² questions

**Checked in Lean, in full.** Lean accepts the whole proof below, its computer step included. The
identity (★) for properties that are not evasive, which joins (Collapsibility) and (Oliver's theorem)
of section 1, is proved in Lean for the groups used here, from the open Lean code of Left to Solve
(GitHub users IvanWest33 and Semyazi, Apache License 2.0). Section 5 says which file holds which step.

## Statement

A property h of graphs on a fixed set of n points is a 0/1 function of the graph that does not
change when the points are relabelled. D(h) is the least depth of a decision tree that computes h
by asking questions "is {x, y} an edge?". h is *monotone* if adding edges never changes it from 1 to
0, and *nontrivial* if it is not constant. Let C_n be the least D(h) over all nontrivial monotone h
on n points. (A property that adding edges can only destroy becomes such an h when the graph is
replaced by its complement and h by 1 − h; D does not change.)

**Theorem.** C_n ≥ (3/8 − o(1)) n² as n → ∞.

Earlier bounds: n²/16 (Rivest, Vuillemin 1976), n²/9 (Kleitman, Kwiatkowski 1980),
n²/4 − o(n²) (Kahn, Saks, Sturtevant 1984), 8n²/25 − o(n²) (Korneffel, Triesch 2010),
n²/3 − o(n²) (Scheidweiler, Triesch 2013). The conjecture of Aanderaa, Karp and Rosenberg is
C_n = n(n−1)/2.

## 1. What is taken from the literature

All of it is refereed, or textbook material.

**(KSS reduction)** (J. Kahn, M. Saks, D. Sturtevant, "A topological approach to evasiveness",
Combinatorica 4 (1984) 297–306, refereed.) Call a monotone h on k points *of case 3* if
h(K_{1,k−1}) = 1 and h(K_{k−1} + K_1) = 0, and let c₃(k) be the least D(h) over such h. If
h(K_{1,k−1}) = 0, then P ↦ h(P ∪ K_{1,k−1}), for graphs P on the k − 1 points other than the centre
of the star, is a nontrivial monotone property on k − 1 points; if h(K_{k−1} + K_1) = 1, then
P ↦ h(P + K_1) is one. Both are restrictions of h, so

  C_k ≥ min(C_{k−1}, c₃(k)).

**(Prime powers)** (same paper.) If Q is a prime power, C_Q = Q(Q−1)/2.

**(Restriction)** (elementary.) If A ⊆ B are graphs and h|[A,B] is h on the graphs G with
A ⊆ G ⊆ B, as a function of the pairs in B − A, then D(h) ≥ D(h|[A,B]); h|[A,B] is *evasive* if
D(h|[A,B]) = |B − A|.

**(Collapsibility)** (same paper.) If a monotone Boolean function g on the subsets of a finite set D
with g(∅) = 0 and g(D) = 1 is not evasive, its complex Δ = {U ⊆ D : g(U) = 0} is collapsible, hence
Z_p-acyclic for every prime p.

**(Oliver's theorem)** (R. Oliver, "Fixed-point sets of group actions on finite acyclic complexes",
Comment. Math. Helv. 50 (1975) 155–177, refereed; used in the same way by Kahn, Saks and
Sturtevant.) If a finite group Γ has a normal p-subgroup P with Γ/P cyclic and Γ acts simplicially
on a finite Z_p-acyclic complex Δ, then the fixed point set |Δ|^Γ has Euler characteristic 1.

The fixed point set is the realisation of the subcomplex of the barycentric subdivision formed by
chains of Γ-invariant faces. A Γ-invariant face is a union of Γ-orbits of points of D, and the poset
of nonempty invariant faces is the face poset of the complex Δ_Γ whose vertices are the Γ-orbits on
D and whose faces are the sets of orbits with union in Δ. So χ(Δ_Γ) = 1, and counting the empty face,

  Σ over sets U of Γ-orbits on D with ∪U ∈ Δ of (−1)^{|U|} = 0.          (★)

**(Primes in progressions)** (de la Vallée Poussin 1896, textbook.) For every ε > 0 and every x
large enough there is a prime p ≡ 11 (mod 12) with (1 − ε)x < p ≤ x; and the largest prime power
Q ≤ n satisfies n − Q = o(n).

## 2. The world for k = 4p + 1 + r

Fix a prime p ≡ 11 (mod 12) and an integer r with 2 ≤ r ≤ p − 3; k = 4p + 1 + r.
Points: v; four groups V_i = {i} × Z_p (i = 1, …, 4); a set R of r points.
The pairs fall into 20 *classes*: s_i = v–V_i, c_i = inside V_i (an *inside*), t_i = R–V_i,
b_ij = V_i–V_j for i < j (a *block*), u = v–R, w = inside R. A *world state* S is a set of classes;
G_S is the graph whose edges are all pairs in the classes of S. For h of case 3 on k points put
f(S) = h(G_S). The function f has the following properties.

**(F) Fixings.** If G_S has a point joined to all others, it contains a copy of K_{1,k−1}, so
f(S) = 1. If G_S has an isolated point, it is a subgraph of a copy of K_{k−1} + K_1, so f(S) = 0.
In G_S (as p ≥ 2 and r ≥ 2): v is joined to all others iff all s_i and u are in S; a point of R iff
all t_i, u and w are; a point of V_i iff s_i, c_i, t_i and every b_ij are. A point is isolated iff
none of those classes is in S.

**(M)** f is monotone. **(Y)** f(σS) = f(S) for every permutation σ of the four groups
(it maps G_S to an isomorphic graph).

**(E) Relabellings.** Let n[a][b] (a and b among the types v, R, V1, …, V4) be nonnegative integers
whose row sums and column sums are the sizes of the types (1, r, p, p, p, p). Then some bijection
π of the points sends exactly n[a][b] points of type a to points of type b. A pair of class (A, B)
goes to a pair of some class (a', b') with n[A][a'] ≥ 1 and n[B][b'] ≥ 1, and, if A = B and
a' = b', with n[A][a'] ≥ 2. Let R(S) be the set of all such classes, for all classes in S. Then
π(G_S) ⊆ G_{R(S)}, so

  f(S) = h(π G_S) ≤ h(G_{R(S)}) = f(R(S)).

Four tables are used (a cell not listed is 0):

| from \ table | T1 | T2 | T3 | T4 |
|---|---|---|---|---|
| v → | v: 1 | V3: 1 | V1: 1 | V2: 1 |
| R → | V1: r | V4: r | V2: r | V2: r |
| V1 → | V4: p | V2: p | V3: p | V4: p |
| V2 → | V2: p | V1: p | v: 1, R: r, V2: p−r−1 | V1: p |
| V3 → | V3: p | R: r, V4: p−r | V1: p−1, V2: 1 | V3: p |
| V4 → | R: r, V1: p−r | v: 1, V3: p−1 | V4: p | v: 1, R: r, V2: p−r−1 |

Each row sums to the size of its type and each column to the size of its type, identically in p
and r. For r ≥ 2 and p ≥ r + 3 every entry is at least 1 and every entry other than the constant 1
is at least 2, so the tables are valid for all such p and r, and R(S) does not depend on p and r.
With the relabellings of V1, …, V4 applied to them they give 72 different maps S ↦ R(S).

**(T) Tests.** Let A ⊆ B be world states such that the classes in B − A (the *free* classes) are
insides and blocks only, with free *weight* at least 6, where a block weighs 1 and an inside 1/2.
Let σ be a permutation of the four groups with σA = A and σB = B. If f(A) = 0, f(B) = 1 and
h|[G_A, G_B] is not evasive, then

  Σ over unions U of σ-orbits of free classes of (−1)^{number of orbits in U} [f(A ∪ U) = 0] = 0.

*Proof.* Let P = (Z_p)^4 act by translations of the groups, fixing v and R; let ω(i, x) = (i, gx)
with g a generator of Z_p^*, σ(i, x) = (σ(i), x), φ = ωσ and Γ = P⟨φ⟩. Conjugating a translation
by ω or by σ gives a translation, so P is normal in Γ, and Γ/P is cyclic. Every class is a union of
P-orbits on pairs, and φ maps the class x onto the class σ(x). So Γ fixes G_A and G_B as sets of
pairs, and acts on the complex Δ of h|[G_A, G_B] (h does not change under relabelling).

The Γ-orbits on the free pairs: P is transitive on the p² pairs of a block, so the orbit of a pair
in a free block is the union of the blocks in the σ-orbit of that block. The P-orbits inside V_i are
the sets D_{i,d} = {{(i, x), (i, x + d)} : x ∈ Z_p} for d ∈ Z_p^*/{±1}, a cyclic group of order
(p − 1)/2 generated by g; φ^m maps D_{i,d} onto D_{σ^m(i), g^m d}. If i lies in a cycle of σ of
length ℓ ≤ 4, the orbit of D_{i,d} contains D_{i, g^{ℓj} d} for all j, and gcd(ℓ, (p − 1)/2) = 1
because p ≡ 11 (mod 12) makes (p − 1)/2 ≡ 5 (mod 6). So the orbit of a pair inside a free V_i is the
union of the insides in the σ-orbit of c_i. Hence the Γ-orbits on the free pairs are exactly the
unions of the classes in the σ-orbits of free classes. If h|[G_A, G_B] is not evasive, Δ is
collapsible (it is not the full simplex, as f(B) = 1, and contains ∅, as f(A) = 0), and (★) is the
displayed sum. ∎

**Computer step.** No 0/1 function f on the 2^20 world states satisfies (F), (M), (Y), (E) and
the identity of (T) for every test with f(A) = 0 and f(B) = 1.

[`code/verify_bound.py`](code/verify_bound.py) checks this. It keeps one value of f for each of the
52,768 classes of world states under permuting the groups, which (Y) allows; it writes (F), (M) and
(E) for class representatives, which suffices because the 72 maps are closed under permuting the
groups; it lists the 28,476 intervals up to permuting the groups and, for each, every σ that fixes
A and B: 44,068 tests. The solver CP-SAT (OR-Tools 9.15) answers INFEASIBLE in 140 s on 4 cores
([`code/run_6.log`](code/run_6.log)).

Controls: without the four tables, the system has a solution even with all tests of weight at
least 5.5, which include the tests above ([`code/run_5.5_control_no_tables.log`](code/run_5.5_control_no_tables.log);
with the tables it has none, [`code/run_5.5.log`](code/run_5.5.log)). With the tables and only the
tests of weight at least 6.5, it has a solution ([`code/run_6.5.log`](code/run_6.5.log)): these
tables do not reach beyond 3/8.

A second program, written separately (its own classes, tests and rule for images of pairs, the four
tables typed in again, tests added as needed), also finds no solution at weight 6 (126 s) and at
weight 5.5.

## 3. The bound for case 3

Let h be of case 3 on k = 4p + 1 + r points as in section 2. Its f has properties (F), (M), (Y)
and (E), so by the computer step it fails the identity of some test (T) with f(A) = 0 and
f(B) = 1. By (T), h|[G_A, G_B] is evasive, and D(h) ≥ |G_B − G_A|. A free block has p² pairs and a
free inside p(p − 1)/2 = p²/2 − p/2, there are at most four insides, and the free weight is at
least 6, so |G_B − G_A| ≥ 6p² − 2p. Hence

  c₃(4p + 1 + r) ≥ 6p² − 2p  for every prime p ≡ 11 (mod 12) and 2 ≤ r ≤ p − 3.

## 4. Every n

Let 0 < ε < 1/5. Take x₀ such that for every x ≥ x₀ there is a prime p ≡ 11 (mod 12) with
(1 − ε)x < p ≤ x, and such that 4εx₀ + 5 ≤ (1 − ε)x₀. For k ≥ 4x₀ + 3 let x = (k − 3)/4 and take such
a p. Then r = k − 1 − 4p = 4(x − p) + 2 satisfies 2 ≤ r < 4εx + 2 ≤ p − 3, so

  c₃(k) ≥ 6p² − 2p ≥ 6(1 − ε)²x² − 2x = (3/8)(1 − ε)²(k − 3)² − (k − 3)/2.

Let Q be the largest prime power ≤ n. By the KSS reduction, applied for k = n, n − 1, …, Q + 1,
and the theorem on prime powers,

  C_n ≥ min( Q(Q − 1)/2 , min over Q < k ≤ n of c₃(k) ) ≥ (3/8)(1 − ε)² n² − o(n²),

since n − Q = o(n). As ε is arbitrary, C_n ≥ (3/8 − o(1)) n². ∎

## 5. Where it is in Lean

| Step | Files |
|---|---|
| the theorem; facts about the definitions | [`Statement.lean`](Statement.lean); [`Checks.lean`](Checks.lean) |
| (★), for a normal subgroup that is commutative of exponent p: from the lemma `oliver_eq` of Left to Solve (copied in the files `Oma*.lean`; licence and notice in [`OLIVER_LICENSE.txt`](OLIVER_LICENSE.txt), [`OLIVER_NOTICE.md`](OLIVER_NOTICE.md)) | [`OliverAb.lean`](OliverAb.lean); [`OmaChain.lean`](OmaChain.lean), [`OmaTree.lean`](OmaTree.lean), [`OmaSmith.lean`](OmaSmith.lean), [`OmaRank.lean`](OmaRank.lean), [`OmaCount.lean`](OmaCount.lean), [`OmaOliver.lean`](OmaOliver.lean) |
| decision trees; restriction, the reduction of Kahn, Saks and Sturtevant, sizes that are prime, the choice of p, section 4 | [`Tree.lean`](Tree.lean); [`Restrict.lean`](Restrict.lean), [`Graphs.lean`](Graphs.lean), [`Chain.lean`](Chain.lean), [`PrimeBase.lean`](PrimeBase.lean), [`PrimeChoice.lean`](PrimeChoice.lean), [`Main.lean`](Main.lean) |
| the points and classes of section 2, (M) and (Y); (E); (F) | [`World.lean`](World.lean), [`Bits.lean`](Bits.lean); [`Relab.lean`](Relab.lean); [`Fix.lean`](Fix.lean) |
| (T): the group, its orbits, the number of free pairs, the sum | [`Gamma.lean`](Gamma.lean), [`FreeOrb.lean`](FreeOrb.lean), [`FreeCard.lean`](FreeCard.lean), [`TestSum.lean`](TestSum.lean), [`TestSem.lean`](TestSem.lean), [`TestThm.lean`](TestThm.lean) |
| the computer step | [`Finite.lean`](Finite.lean) (the properties of f), [`Checker.lean`](Checker.lean) and [`Prep.lean`](Prep.lean) (a checker of certificates, proved correct), [`CertData.lean`](CertData.lean) (the certificate), [`CertCheck.lean`](CertCheck.lean) (the kernel runs the checker on it) |
| section 3 | [`Case3Def.lean`](Case3Def.lean), [`Case3.lean`](Case3.lean) |

Two differences from the text above. In Lean the reduction stops at the largest prime below n that is
close enough to n, not at a prime power. And the computer step is not a solver's answer: it is a
certificate of 6,365 small deductions that uses 149 of the 44,068 tests, and Lean's kernel goes
through it in about 80 seconds.
