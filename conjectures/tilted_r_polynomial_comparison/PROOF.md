# Tilted R-polynomials in type A: the proof

**This is the written proof. Both theorems are now also machine-checked (Theorem A
since 6 December 2026, Theorem B since the evening of the same day), by Lean proofs that
use none of the cited statements below, only the definitions of the two papers.** The
written proof was read line by line twice, by two sessions that did not write it, worked
separately and tried to break it; neither found a hole. Three sets of programs, written
separately, test the two theorems and the steps of the argument on small cases (section
6). The text below is unchanged and is kept as the written argument it was; it is no
longer what the result rests on.

**What is checked in Lean (since 6 December 2026): both theorems.** The Lean claim
([`Statement.lean`](Statement.lean), [`Proof.lean`](Proof.lean) and 72 helper files; the
checker's output is on the [result's page](README.md#machine-check)) has no hypothesis.
For Theorem A it contains Conjecture 6.23 itself: for every finite field K with q
elements, all permutations u, v and every **a** with u ≤_**a** v, the set of complete
flags of K^n that satisfy the rank conditions of GGG Definition 4.1 does not depend on
**a**, and its number of elements is the path formula of Conjecture 6.23, for every
reflection ordering. On the way it also proves the combinatorial core: for every n,
every pair u, v has some **a** with u ≲_**a** v; for every commutative ring, unit t and
reflection ordering, the path formula satisfies the four rules (1) to (4) of GGG
Proposition 6.19 (C7 below) and is the only family that does; the numbers of increasing
marked paths do not depend on the reflection ordering (Claim 1 in the proof of Lemma 3);
and Lemma 3. The Lean files prove what they need of C1 to C6 and of sections 2 to 4
themselves, prove Claim 1 of Lemma 3 directly for the symmetric group, and prove that
the point counts satisfy the four rules (the content of C7) by their own route, with
linear algebra over K rather than GGG's Deodhar decomposition and Plücker coordinates.
For Theorem B it contains Conjecture 4.15: with HY's affine Weyl group modelled as the
group of affine permutations of the integers, for every sufficiently dominant regular μ,
all x, u, v with u ≤_x v and every family obeying HY's three rules for R-polynomials,
HY's tilted R-polynomial equals the path formula and, at q = #K, the number of points of
GGG's variety over K. **The Lean proof of Theorem B uses none of C1 to C10 and takes a
different route from section 5:** it does not use HY Theorem 4.8 (C10), HY Proposition
2.2 or Schremmer's theorem, but applies Dyer's path formula for Coxeter groups (from a
public Lean library) to the affine symmetric group and shows directly that the
increasing chains it counts are the increasing minimal-weight paths of section 2 (the
route is on the [result's page](README.md#idea-of-the-proof)). So the Lean proofs use no
theorem of GGG or HY and none of C1 to C10, only the definitions. From 4 to 6 December
2026 only the combinatorial core was in Lean and C7 was cited; until the evening of
6 December 2026 Theorem B was a proof on paper only.

**What the written proof rests on.** It uses theorems that the two source papers
state with proofs (C2 to C7 and C10 in section 1). Both papers are preprints and are
not refereed. Those theorems were tested by computer on small cases. The second review
also read the proofs behind C2 to C7 in the source (one of them, GGG Theorem 3.3, only
in outline) and the steps of the proof of C10; it did not go below them, to the
earlier facts those proofs start from. A mistake in one of them would be a mistake in
this written proof, but not in the Lean proofs.

## Claims

Notation is in section 0. GGG is Gao, Gao, Gao, arXiv:2602.05326v2; HY is He, Yu,
arXiv:2610.14991v1. Numbers of statements in both were counted from the TeX sources;
the authors' labels are given at first use.

**Theorem A (Conjecture 6.23 of GGG).** Let $`u, v \in S_n`$ and let $`\gamma`$ be a
reflection ordering of $`\Phi^+`$. Then
```math
R^{\mathrm{tilt,GGG}}_{u,v}(q) = q^{\ell(u,v)/2} \sum_{P} \left(q^{1/2} - q^{-1/2}\right)^{\ell(P)},
```
the sum over all directed paths $`P`$ from $`u`$ to $`v`$ in the tilted Bruhat interval graph
of $`[u,v]`$ whose labels strictly increase for $`\gamma`$.

*Kind:* full resolution of Conjecture 6.23 as printed. *Rests on:* theorems of GGG (a
preprint, not refereed) listed in section 1, and published results of Postnikov,
Björner, and Brenti-Fomin-Postnikov. It does **not** use HY. (This is what the written
proof below rests on. The Lean proof of Theorem A, machine-checked since 6 December
2026, uses none of these theorems, only GGG's definitions.)

**Theorem B (Conjecture 4.15 of HY).** For all $`u, v \in S_n`$,
$`R^{\mathrm{tilt}}_{u,v}(q) = R^{\mathrm{tilt,GGG}}_{u,v}(q)`$, where the left side is
HY's tilted R-polynomial.

*Kind:* full resolution of Conjecture 4.15. *Rests on:* Theorem A and, in addition,
Theorem 4.8 of HY (`thm:R-poly`; a preprint, not refereed). Of that theorem only the
case of one reflection order is needed, the order HY build in their proof (see C10).
(This is what the written proof below rests on. The Lean proof of Theorem B,
machine-checked since 6 December 2026, uses neither HY Theorem 4.8 nor any other of the
cited statements, only the definitions of GGG and HY, and takes another route.)

Both proofs are short once the cited theorems are granted. The work is in section 3:
the path sum satisfies the four recurrences that define GGG's polynomial.

## 0. Notation

$`W = S_n`$; a permutation $`w`$ is written $`w_1 \dots w_n`$, and $`w t_{ij}`$ is $`w`$ with the
entries in positions $`i < j`$ exchanged; $`s_k = t_{k,k+1}`$. $`\Phi^+ = \{e_i - e_j : i<j\}`$;
the root $`\beta = e_i - e_j`$ has reflection $`t_\beta = t_{ij}`$ and coroot
$`\beta^\vee = \alpha_i^\vee + \dots + \alpha_{j-1}^\vee`$. Coweights
$`\lambda = \sum_k \lambda_k \alpha_k^\vee`$ are compared coordinate by coordinate.
$`w(\beta) := e_{w_i} - e_{w_j}`$, so $`w(\beta) > 0`$ iff $`w_i < w_j`$ iff
$`\ell(w t_\beta) > \ell(w)`$, and $`(ws)(s\beta) = w(\beta)`$ for a simple reflection $`s`$.
$`s_k`$ acts on coweights by $`s_k\lambda = \lambda - \langle\alpha_k,\lambda\rangle\alpha_k^\vee`$,
$`\langle\alpha_k,\lambda\rangle = 2\lambda_k - \lambda_{k-1} - \lambda_{k+1}`$
($`\lambda_0 = \lambda_n = 0`$).

*Quantum Bruhat graph* $`\Gamma_n`$: edge $`w \to wt_\beta`$ of weight $`0`$ if
$`\ell(wt_\beta) = \ell(w)+1`$, of weight $`\beta^\vee`$ if
$`\ell(wt_\beta) = \ell(w) + 1 - \langle 2\rho, \beta^\vee\rangle`$. $`\ell(u,v)`$ is the
length of a shortest path, $`\mathrm{wt}(u,v) = d(u,v)`$ the weight of a shortest path
(well defined by C1). For every $`w`$ and $`k`$, $`w \to ws_k`$ is an edge of $`\Gamma_n`$, of
weight $`0`$ if $`w_k < w_{k+1}`$ and $`\alpha_k^\vee`$ otherwise.

*Tilted interval* (GGG Definition 2.16): $`[u,v] = \{w : \ell(u,w)+\ell(w,v) = \ell(u,v)\}`$
with $`x \preceq y`$ iff $`\ell(u,x)+\ell(x,y)+\ell(y,v) = \ell(u,v)`$. The *tilted Bruhat
interval graph* has vertex set $`[u,v]`$ and an edge $`w \to wt_{ij}`$, labelled
$`e_i - e_j`$, whenever $`w \prec wt_{ij}`$.

*Tilted Bruhat graph* TBG (HY Definition 4.4): for every $`w`$ and every
$`\beta \in \Phi^+`$ an edge $`w \xrightarrow{\beta} wt_\beta`$, of weight $`0`$ if
$`w(\beta) > 0`$ and $`\beta^\vee`$ if $`w(\beta) < 0`$. The weight $`\mathrm{wt}(p)`$ of a path
is the sum of its edge weights, $`\ell(p)`$ its number of edges.

*Reflection ordering:* a total order on $`\Phi^+`$ in which $`e_i - e_k`$ lies between
$`e_i - e_j`$ and $`e_j - e_k`$ for all $`i<j<k`$ (GGG Section 2; in type A this is Dyer's
definition used by HY). The reverse of a reflection ordering is one.

*Path sums.* For a reflection ordering $`\lhd`$, $`x, y \in W`$ and a coweight $`\lambda`$:
```math
\Gamma^{\lhd}_{x,y}[\lambda] := \sum_p z^{\ell(p)} \in \mathbb Z[z],
```
over the TBG paths $`p`$ from $`x`$ to $`y`$ with strictly $`\lhd`$-increasing labels and
$`\mathrm{wt}(p) = \lambda`$. Put $`P^{\lhd}_{x,y} := \Gamma^{\lhd}_{x,y}[\mathrm{wt}(x,y)]`$.

*GGG's orders.* $`\le_r`$ is the order $`r < r+1 < \dots < n < 1 < \dots < r-1`$ on $`[n]`$,
and on $`k`$-subsets $`A \le_r B`$ means: after sorting both by $`\le_r`$, each element of
$`A`$ is $`\le_r`$ the corresponding element of $`B`$. Equivalently: $`\#(A\cap I) \ge \#(B\cap I)`$
for every initial segment $`I`$ of $`([n], \le_r)`$. $`w[k] = \{w_1,\dots,w_k\}`$. For
$`\mathbf a \in [n]^n`$: $`\mathrm{Des}_{\mathbf a}(w) = \{k : a_k = a_{k+1},\ w_k >_{a_k} w_{k+1}\}`$,
$`\mathrm{Asc}_{\mathbf a}(w) = \{k : a_k = a_{k+1},\ w_k <_{a_k} w_{k+1}\}`$, and
$`\ell_{\mathbf a}(w) = \#\{(i,j) : i<j,\ w_i >_{a_i} w_j\}`$.

## 1. What is used from the literature

- **C1** (Postnikov, Proc. AMS 133 (2005), Lemma 1; as stated in GGG Lemma 2.12,
  `lemma:shortest-length-equals-weight`; the same statement is HY Lemma 1.2). All shortest
  paths from $`u`$ to $`v`$ in $`\Gamma_n`$ have the same weight $`\mathrm{wt}(u,v)`$; every
  path from $`u`$ to $`v`$ has weight $`\ge \mathrm{wt}(u,v)`$; a path of weight exactly
  $`\mathrm{wt}(u,v)`$ is shortest. (The last clause is elementary: an edge of weight
  $`0`$ raises the length of the permutation by 1 and an edge of weight $`\alpha^\vee`$
  changes it by $`1 - \langle 2\rho, \alpha^\vee\rangle`$, so a path from $`u`$ to $`v`$ of
  weight $`d`$ has $`\ell(v) - \ell(u) + \langle 2\rho, d\rangle`$ edges, and the weight
  fixes the number of edges.) Consequence: if $`w \in [u,v]`$ then
  $`\mathrm{wt}(u,w) + \mathrm{wt}(w,v) = \mathrm{wt}(u,v)`$.
- **C2** (GGG Theorem 3.3 `thm:weight-distance` and Lemma 3.9 `lemma:r-comparable`).
  $`d_k(u,v) = \mathrm{depth}(u[k], v[k])`$, the depth of the lattice path from $`(1,0)`$
  whose $`i`$-th step is up if $`i \in A\setminus B`$, down if $`i \in B \setminus A`$, flat
  otherwise ($`A = u[k]`$, $`B = v[k]`$); and $`A \le_r B`$ iff this path passes through
  $`(r, -\mathrm{depth}(A,B))`$. After $`r-1`$ steps the path is at height
  $`N_r(A) - N_r(B)`$ with $`N_r(X) := \#(X \cap \{1,\dots,r-1\})`$. Hence:
  **(W)** if $`u[k] \le_r v[k]`$ then $`d_k(u,v) = N_r(v[k]) - N_r(u[k])`$.
  (GGG print this with $`[a_k]`$ in place of $`\{1,\dots,a_k-1\}`$ inside the proof of
  Theorem 3.13; that is off by one, e.g. $`A=\{1\}`$, $`B=\{2\}`$, $`r=1`$. (W) is what Lemma
  3.9 gives, and `lemmas.py` checks it.)
- **C3** (GGG Definition 3.8, Corollary 3.11 `cor:alter-a-lesssim`, Theorem 3.18
  `thm:length-rank-function`, Corollary 3.19). $`u \lesssim_{\mathbf a} v`$ iff
  $`u[k] \le_{a_k} v[k]`$ and $`u[k] \le_{a_{k+1}} v[k]`$ for all $`k \in [n-1]`$.
  $`\lesssim_{\mathbf a}`$ is a partial order, and if $`u \lesssim_{\mathbf a} v`$ then
  $`\ell(u,v) = \ell_{\mathbf a}(v) - \ell_{\mathbf a}(u)`$.
- **C4** (GGG Theorem 3.12 `thm:lesssim-exist`, Theorem 3.13 `thm:tilted-criterion`).
  For all $`u, v`$ there is $`\mathbf a`$ with $`u \lesssim_{\mathbf a} v`$. If
  $`u \lesssim_{\mathbf a} v`$, then $`w \in [u,v]`$ iff
  $`u \lesssim_{\mathbf a} w \lesssim_{\mathbf a} v`$.
  Consequence **(S)**: if $`u \lesssim_{\mathbf a} v`$ and $`x \preceq y`$ in $`[u,v]`$, then
  $`x \lesssim_{\mathbf a} y`$. (Proof: $`y \in [u,v]`$ gives $`u \lesssim_{\mathbf a} y`$;
  $`x \preceq y`$ gives $`\ell(u,x)+\ell(x,y) = \ell(u,y)`$, so $`x \in [u,y]`$ and
  $`x \lesssim_{\mathbf a} y`$. This is GGG Corollary 3.14.)
- **C5** (GGG Theorem 3.23 `thm:lifting`). If $`u \lesssim_{\mathbf a} v`$ and
  $`k \in \mathrm{Des}_{\mathbf a}(v) \cap \mathrm{Asc}_{\mathbf a}(u)`$, then
  $`us_k \lesssim_{\mathbf a} v`$ and $`u \lesssim_{\mathbf a} vs_k`$.
- **C6** (GGG Definition 3.27 and the line after it, Lemma 3.31 `lemma:u<flatten(a)v`).
  With $`a_{n+1} := 1`$ and $`\mathrm{Jump}_{\mathbf a} = \{j \in [n] : a_j \ne a_{j+1}\}`$:
  $`|\mathrm{Jump}_{\mathrm{flatten}(\mathbf a)}| = |\mathrm{Jump}_{\mathbf a}| - 1`$; and
  if $`u \lesssim_{\mathbf a} v`$ and $`v`$ is $`\mathbf a`$-flattenable then
  $`u \lesssim_{\mathrm{flatten}(\mathbf a)} v`$.
- **C7** (GGG Propositions 6.18 and 6.19, `prop:r-poly-1`, `prop:r-poly-2`).
  $`R^{\mathrm{tilt,GGG}}_{u,v}(q) := \#\mathcal T^\circ_{u,v}(\mathbb F_q)`$ equals
  $`R_{u,v,\mathbf a}(q)`$ for every $`\mathbf a`$ with $`u \lesssim_{\mathbf a} v`$, where
  the family $`R_{u,v,\mathbf a}`$ satisfies: (1) $`R_{u,v,\mathbf a} = 1`$ if $`u = v`$;
  (2) $`R_{u,v,\mathbf a} = 0`$ if $`u \not\lesssim_{\mathbf a} v`$; (3) if
  $`u \lesssim_{\mathbf a} v`$ and $`i \in \mathrm{Des}_{\mathbf a}(v)`$, then
  $`R_{u,v,\mathbf a} = R_{us_i,vs_i,\mathbf a}`$ when $`i \in \mathrm{Des}_{\mathbf a}(u)`$
  and $`R_{u,v,\mathbf a} = q R_{us_i,vs_i,\mathbf a} + (q-1) R_{u,vs_i,\mathbf a}`$ when
  $`i \in \mathrm{Asc}_{\mathbf a}(u)`$; (4) if $`u \lesssim_{\mathbf a} v`$ and
  $`\mathrm{Des}_{\mathbf a}(v) = \emptyset`$, then
  $`R_{u,v,\mathbf a} = R_{u,v,\mathrm{flatten}(\mathbf a)}`$.
  *Where the weight of Theorem A sits.* C7 is the one cited statement that connects
  the variety to the recurrences. GGG's proof of Proposition 6.19 is one line ("This
  follows immediately from Proposition 6.18 and the recursive structure of tilted
  distinguished subwords"), and Proposition 6.18 is stated as a corollary of their
  tilted Deodhar decomposition (`prop:tilted-deodhar-cell`). The writer of this proof
  did not check that chain. The first review tested C7 directly, by counting the points
  of the variety over finite fields for $`n \le 5`$ (`scripts/independent/rv_points.py`,
  section 6). The second review read the chain: rule (3) follows from GGG Theorem 4.21
  with Theorem 4.4, Propositions 4.17 and 6.11(3)-(5) and Corollary 4.10, by counting
  the points in the fibres of the map that forgets the $`i`$-th space of a flag, and the
  restriction to regular words in GGG Theorem 6.13 is not needed for it. The classical
  facts that Theorem 4.21 starts from (GGG Proposition 4.6 and Theorem 4.7) were not
  checked. The second review also counted the points again with a program of its own
  (`scripts/second_review/rv2_points.py`, section 6).
  *Since 6 December 2026* C7 is no longer only cited: the Lean files prove, by a
  different route (tops of vectors and rank conditions over a finite field, not GGG's
  Deodhar decomposition or Plücker coordinates), that for every finite field the set of
  points of $`\mathcal T^\circ_{u,v,\mathbf a}`$ does not depend on $`\mathbf a`$ with
  $`u \le_{\mathbf a} v`$ and that its number of points is the path formula of
  Conjecture 6.23 (on the way, that the point counts satisfy (1) to (4)). The text
  above is kept as the written citation it was.
- **C8** (Björner 1984, as GGG Lemma 2.3 `lemma:bjorner-reflection-order`). The map
  sending a reduced word $`s_{i_1}\cdots s_{i_N}`$ of $`w_0`$ to the sequence
  $`\gamma_j = s_{i_1}\cdots s_{i_{j-1}}(\alpha_{i_j})`$ is a bijection onto the
  reflection orderings. (So the reflection orderings of section 0 are the ones of C9,
  which are defined through reduced words of $`w_0`$.)
- **C9** (Brenti, Fomin, Postnikov, IMRN 1999, arXiv:math/9805079, Theorem 3.1 and
  Proposition 2.5. These are the numbers under which He and Yu cite them, presumably
  the journal's; the journal was not opened. In the arXiv version, v1, the same
  statements are Theorem 3.3, `th:main-W`, and Proposition 2.4,
  `pro:invariant-product`). Over a field $`K`$ of characteristic 0 let $`E_1, E_2`$ be
  multiplicative functions on $`\Phi^+`$ with $`E_1(\beta) \ne E_2(\beta)`$, $`\kappa`$ a
  scalar, and $`R_\tau(w) = w + \varepsilon c\, \tau w`$ with
  $`c = \kappa E_1(\beta)/(E_1(\beta)-E_2(\beta))`$ if $`\ell(\tau w) > \ell(w)`$ and
  $`c = \kappa E_2(\beta)/(E_1(\beta)-E_2(\beta))`$ if $`\ell(\tau w) < \ell(w)`$
  ($`\tau = t_\beta`$). Then the product of the $`R_\tau`$ taken along a reflection ordering
  does not depend on the reflection ordering.
- **C10** (HY Theorem 4.8, `thm:R-poly`; used only for Theorem B). For every reflection
  order $`\preceq`$: $`R^{\mathrm{tilt}}_{u,v}(q) = q^{\ell(u,v)/2}\sum_p (q^{1/2}-q^{-1/2})^{\ell(p)}`$
  over the TBG paths from $`u`$ to $`v`$ with $`\preceq`$-increasing labels and weight
  $`\mathrm{wt}(u,v)`$.
  *How much of it is needed.* HY prove this directly for one reflection order, which
  they build in the proof; call it $`\preceq_0`$. For the other orders they quote that
  the right side does not depend on the order ("cf." Schremmer and C9). Theorem B
  needs C10 for $`\preceq_0`$ only, because Lemma 3 below proves that independence here,
  from C9.

## 2. Lemmas

**Lemma 1 (edges).** For $`w \in W`$ and $`i<j`$: $`\mathrm{wt}(w, wt_{ij}) = 0`$ if
$`w_i < w_j`$ and $`= (e_i-e_j)^\vee`$ if $`w_i > w_j`$. So the weight of every TBG edge
$`x \to y`$ is $`\mathrm{wt}(x,y)`$.

*Proof.* By C2, $`d_k(w, wt_{ij}) = \mathrm{depth}(w[k], wt_{ij}[k])`$. For $`k < i`$ or
$`k \ge j`$ the two sets are equal and the depth is 0. For $`i \le k < j`$ the path has one
up step, at $`w_i`$, and one down step, at $`w_j`$; its depth is 0 if $`w_i < w_j`$ and 1 if
$`w_j < w_i`$. $`\square`$

**Lemma 2 (paths of minimal weight).** Let $`p: u = u_0 \to u_1 \to \dots \to u_r = v`$
be a TBG path. Then $`\mathrm{wt}(p) \ge \mathrm{wt}(u,v)`$, with equality iff
$`u_{j-1} \preceq u_j`$ in $`[u,v]`$ for all $`j`$ (in particular all $`u_j \in [u,v]`$).
In that case also $`u_i \preceq u_j`$ in $`[u,v]`$ for all $`0 \le i \le j \le r`$, not only
for consecutive vertices.
Hence the TBG paths from $`u`$ to $`v`$ of weight $`\mathrm{wt}(u,v)`$ are exactly the
directed paths from $`u`$ to $`v`$ in the tilted Bruhat interval graph of $`[u,v]`$.

*Proof.* Replace each edge $`u_{j-1} \to u_j`$ by a shortest path of $`\Gamma_n`$; by C1 and
Lemma 1 it has the same weight. The result is a path $`\pi`$ of $`\Gamma_n`$ from $`u`$ to $`v`$
with $`\mathrm{wt}(\pi) = \mathrm{wt}(p)`$ and length $`\sum_j \ell(u_{j-1},u_j)`$. By C1,
$`\mathrm{wt}(\pi) \ge \mathrm{wt}(u,v)`$, with equality iff $`\pi`$ is shortest, that is
iff $`\sum_j \ell(u_{j-1},u_j) = \ell(u,v)`$. If this holds, then for each $`j`$ the
triangle inequality gives
$`\ell(u,v) \le \ell(u,u_{j-1}) + \ell(u_{j-1},u_j) + \ell(u_j,v) \le \sum_i \ell(u_{i-1},u_i) = \ell(u,v)`$,
so $`u_{j-1}, u_j \in [u,v]`$ and $`u_{j-1} \preceq u_j`$. The same holds for any
$`i \le j`$: the triangle inequality along the three stretches of the path gives
$`\ell(u,v) \le \ell(u,u_i) + \ell(u_i,u_j) + \ell(u_j,v) \le \sum_m \ell(u_{m-1},u_m) = \ell(u,v)`$,
so $`u_i \preceq u_j`$ in $`[u,v]`$. Conversely, if
$`u_{j-1} \preceq u_j`$ for all $`j`$, then
$`\ell(u,u_{j-1}) + \ell(u_{j-1},u_j) + \ell(u_j,v) = \ell(u,v) = \ell(u,u_j) + \ell(u_j,v)`$
gives $`\ell(u,u_j) = \ell(u,u_{j-1}) + \ell(u_{j-1},u_j)`$, and by induction
$`\ell(u,v) = \sum_j \ell(u_{j-1},u_j)`$. The last sentence follows because an edge of a
minimal-weight path joins $`w`$ and $`wt_{ij}`$ with $`w \preceq wt_{ij}`$, $`w \neq wt_{ij}`$.
$`\square`$

**Lemma 3 (independence of the reflection ordering).** $`P^{\lhd}_{x,y}`$ does not
depend on $`\lhd`$. Write $`P_{x,y}`$.

*Proof.* A *marked path* is a TBG path together with an integer $`m_j`$ for each edge,
$`m_j \ge 0`$ if the edge has weight 0 and $`m_j \ge 1`$ otherwise; its weight is
$`\sum_j m_j \beta_j^\vee`$ ($`\beta_j`$ the labels). Let $`D^{\lhd}_{x,y}[\lambda]`$ be the
sum of $`z^{\ell}`$ over $`\lhd`$-increasing marked paths from $`x`$ to $`y`$ of weight
$`\lambda`$.

*Claim 1: $`D^{\lhd}_{x,y}[\lambda]`$ does not depend on $`\lhd`$.* In C9 take
$`K = \mathrm{Frac}(\mathbb Q[z][[X_1,\dots,X_{n-1}]])`$, $`E_1 = 1`$,
$`E_2(e_i - e_j) = X^{e_i-e_j} := X_i X_{i+1}\cdots X_{j-1}`$ (multiplicative, never 1),
$`\kappa = 1`$, $`\varepsilon = z`$. Then $`R_\tau(w) = w + z\,c\,\tau w`$ with
$`c = 1/(1-X^\beta) = \sum_{m\ge 0} X^{m\beta}`$ if $`\ell(\tau w) > \ell(w)`$ and
$`c = X^\beta/(1-X^\beta) = \sum_{m \ge 1} X^{m\beta}`$ otherwise. Write
$`X^\lambda = \prod_k X_k^{\lambda_k}`$, so that $`X^{m\beta} = X^{m\beta^\vee}`$ in the
coordinates of section 0. For a reflection
ordering $`\gamma_1, \dots, \gamma_N`$ expand $`(R_{\gamma_1}\cdots R_{\gamma_N})(x^{-1})`$
(the rightmost operator acts first): choosing the second summand of $`R_{\gamma_i}`$ for
$`i = i_1 > i_2 > \dots > i_r`$ produces
$`(x\, t_{\gamma_{i_1}} \cdots t_{\gamma_{i_r}})^{-1}`$, and since
$`\ell(\tau w) > \ell(w)`$ iff $`\ell(w^{-1}\tau) > \ell(w^{-1})`$, the coefficient is $`z^r`$
times the generating function of the marks of the TBG path
$`x \to x t_{\gamma_{i_1}} \to x t_{\gamma_{i_1}} t_{\gamma_{i_2}} \to \cdots`$, whose
labels increase for the reverse ordering $`\gamma^{\mathrm{rev}}`$. So the coefficient of
$`z^r X^\lambda y^{-1}`$ is the number of $`\gamma^{\mathrm{rev}}`$-increasing marked paths
from $`x`$ to $`y`$ of length $`r`$ and weight $`\lambda`$. By C9 it does not depend on
$`\gamma`$, and every reflection ordering is a $`\gamma^{\mathrm{rev}}`$. (This is
Schremmer's invariance for the double Bruhat graph, arXiv:2306.05933v2, label
`cor:reflectionOrderInvariance`, which HY cite as [Sch25a, Corollary 4.9]; he derives
it from C9 in the same way.)

*Note of 4 December 2026.* Claim 1, the type A case of the theorem of Brenti, Fomin and
Postnikov (C9) that it uses, read coefficient by coefficient, is now machine-checked
(`MarkedInv` in [`Statement.lean`](Statement.lean), proved in `MarkedInvProof.lean`). The
Lean proof does not go through C9 or C8: it shows directly that any two reflection
orderings of $`S_n`$ are joined by two kinds of moves, the exchange of two adjacent roots
with four different indices and the reversal of an adjacent triple $`ij, ik, jk`$, and that
each move keeps the counts, by an explicit matching of marked paths. Claim 2 and Lemma 3
itself are machine-checked as well (`Marked.lean`).

*Claim 2: $`D^{\lhd}_{x,y}[\mathrm{wt}(x,y)] = \Gamma^{\lhd}_{x,y}[\mathrm{wt}(x,y)]`$.*
Let a marked path of weight $`\mathrm{wt}(x,y)`$ have underlying TBG path $`p`$ and let
$`\delta_j \in \{0,1\}`$ be the least mark allowed on its $`j`$-th edge. Then
$`\mathrm{wt}(p) = \sum_j \delta_j\beta_j^\vee \le \sum_j m_j\beta_j^\vee = \mathrm{wt}(x,y) \le \mathrm{wt}(p)`$
by Lemma 2, so $`\sum_j (m_j - \delta_j)\beta_j^\vee = 0`$ and $`m_j = \delta_j`$ for all
$`j`$. So marked paths of weight $`\mathrm{wt}(x,y)`$ are the TBG paths of weight
$`\mathrm{wt}(x,y)`$ with their least marks. $`\square`$

*Remark.* The restriction to minimal weight matters: $`\Gamma^{\lhd}_{x,y}[\lambda]`$ for
larger $`\lambda`$ does depend on $`\lhd`$ (`lemmas.py`, 336 differences in $`S_4`$).

**Lemma 4 (two orderings).** Fix $`k \in [n-1]`$, $`s = s_k`$, $`\alpha = \alpha_k`$. There
are reflection orderings $`\prec\; = (\beta_1, \dots, \beta_{N-1}, \alpha)`$ and
$`\prec' = (\alpha, s\beta_1, \dots, s\beta_{N-1})`$.

*Proof.* Let $`k' = n-k`$, so $`w_0(\alpha_{k'}) = -\alpha_k`$ and
$`w_0 s_{k'} w_0^{-1} = s_k`$. Take a reduced word $`s_{i_1}\cdots s_{i_{N-1}}s_{k'}`$ of
$`w_0`$. Its sequence (C8) ends with
$`s_{i_1}\cdots s_{i_{N-1}}(\alpha_{k'}) = w_0 s_{k'}(\alpha_{k'}) = \alpha_k`$; call it
$`\prec`$. The word $`s_k s_{i_1} \cdots s_{i_{N-1}}`$ represents
$`s_k w_0 s_{k'} = w_0`$ and has $`N`$ letters, so it is reduced; its sequence is
$`\alpha_k, s_k\beta_1, \dots, s_k\beta_{N-1}`$. $`\square`$

For the rest of the section fix $`k`$, $`s`$, $`\alpha`$, $`\prec`$, $`\prec'`$ as in Lemma 4.
Let $`\omega(w)`$ be the weight of the TBG edge $`w \xrightarrow{\alpha} ws`$:
$`\omega(w) = 0`$ if $`w_k < w_{k+1}`$ and $`\alpha^\vee`$ if $`w_k > w_{k+1}`$. So
$`\omega(w) + \omega(ws) = \alpha^\vee`$ and $`s\,\omega(w) = -\omega(w)`$. Let
$`F_{x,y}[\lambda]`$ (resp. $`F'_{x,y}[\lambda]`$) be the sum of $`z^{\ell(p)}`$ over the
$`\prec`$-increasing (resp. $`\prec'`$-increasing) TBG paths from $`x`$ to $`y`$ of weight
$`\lambda`$ in which the label $`\alpha`$ does not occur.

**Lemma 5 (splitting).** For all $`x, y`$ and $`\lambda`$:

- (a) $`\Gamma^{\prec}_{x,y}[\lambda] = F_{x,y}[\lambda] + z\,F_{x,ys}[\lambda - \omega(ys)]`$;
- (b) $`\Gamma^{\prec'}_{x,y}[\lambda] = F'_{x,y}[\lambda] + z\,F'_{xs,y}[\lambda - \omega(x)]`$;
- (c) $`F'_{xs,ys}[s\lambda] = F_{x,y}[\lambda]`$.

*Proof.* (a) $`\alpha`$ is the largest label for $`\prec`$, so an increasing path either
avoids $`\alpha`$ or ends with the edge $`ys \xrightarrow{\alpha} y`$, of weight
$`\omega(ys)`$, after an $`\alpha`$-free increasing path from $`x`$ to $`ys`$. (b) The same with
$`\alpha`$ smallest: the path avoids $`\alpha`$ or starts with $`x \xrightarrow{\alpha} xs`$.
(c) Send an $`\alpha`$-free path $`x_0 \to \dots \to x_r`$ with labels $`\beta_1,\dots,\beta_r`$
to $`x_0s \to \dots \to x_rs`$. As $`s`$ permutes $`\Phi^+ \setminus \{\alpha\}`$ and
$`(x_{j-1}s)\,t_{s\beta_j} = x_{j-1}t_{\beta_j}s = x_js`$, this is an $`\alpha`$-free TBG
path with labels $`s\beta_1, \dots, s\beta_r`$; it is $`\prec'`$-increasing iff the
original is $`\prec`$-increasing (Lemma 4); and since $`(x_{j-1}s)(s\beta_j) = x_{j-1}(\beta_j)`$
its $`j`$-th edge has weight $`0`$ or $`(s\beta_j)^\vee = s(\beta_j^\vee)`$ according as the
original edge has weight 0 or $`\beta_j^\vee`$. So the weight is multiplied by $`s`$. The
map is a bijection (apply it again). $`\square`$

**Lemma 6 (weights).** Let $`a_k = a_{k+1} = r`$, $`u \lesssim_{\mathbf a} v`$,
$`d = \mathrm{wt}(u,v)`$, and $`b(w) := [w_k < r] - [w_{k+1} < r]`$.

- (i) $`\langle\alpha, d\rangle = b(v) - b(u)`$.
- (ii) If also $`us \lesssim_{\mathbf a} vs`$, then $`\mathrm{wt}(us,vs) = s\,d`$.
- (iii) $`b(w)\alpha^\vee = \alpha^\vee - \omega(w)`$ if $`k \in \mathrm{Des}_{\mathbf a}(w)`$,
  and $`b(w)\alpha^\vee = -\omega(w)`$ if $`k \in \mathrm{Asc}_{\mathbf a}(w)`$.

*Proof.* (i) By C3, $`u[j] \le_{a_j} v[j]`$ and $`u[j] \le_{a_{j+1}} v[j]`$ for
$`j \in [n-1]`$; for $`j \in \{k-1, k, k+1\}\cap[n-1]`$ one of the two indices is $`k`$ or
$`k+1`$, so $`u[j] \le_r v[j]`$. By (W), $`d_j = N_r(v[j]) - N_r(u[j])`$ for these $`j`$, and
the same formula gives $`0 = d_0 = d_n`$. Since $`N_r(w[k]) - N_r(w[k-1]) = [w_k<r]`$ and
$`N_r(w[k+1]) - N_r(w[k]) = [w_{k+1}<r]`$, we get
$`2d_k - d_{k-1} - d_{k+1} = b(v) - b(u)`$.
(ii) $`us[j] = u[j]`$ and $`vs[j] = v[j]`$ for $`j \ne k`$, so $`d_j(us,vs) = d_j`$ by C2. For
$`j = k`$: $`us[k] \le_r vs[k]`$, so by (W)
$`d_k(us,vs) = N_r(vs[k]) - N_r(us[k]) = d_k - b(v) + b(u) = d_k - \langle\alpha,d\rangle`$.
These are the coordinates of $`s\,d`$.
(iii) In $`\le_r`$ the values $`\ge r`$ come first, then the values $`< r`$, each block in
its natural order. $`w_k >_r w_{k+1}`$ means: same block and $`w_k > w_{k+1}`$ (then
$`b = 0`$, $`\omega = \alpha^\vee`$), or $`w_k < r \le w_{k+1}`$ (then $`b = 1`$,
$`\omega = 0`$). $`w_k <_r w_{k+1}`$ means: same block and $`w_k < w_{k+1}`$ ($`b = 0`$,
$`\omega = 0`$), or $`w_{k+1} < r \le w_k`$ ($`b = -1`$, $`\omega = \alpha^\vee`$). $`\square`$

**Lemma 7 (order).** Let $`a_k = a_{k+1} = r`$.

- (i) If $`k \in \mathrm{Des}_{\mathbf a}(w)`$, then $`ws \lesssim_{\mathbf a} w`$,
  $`\ell(ws, w) = 1`$, $`\mathrm{wt}(ws,w) = \omega(ws)`$ and
  $`\ell_{\mathbf a}(ws) = \ell_{\mathbf a}(w) - 1`$.
- (ii) If $`u \lesssim_{\mathbf a} v`$ and $`k \in \mathrm{Des}_{\mathbf a}(u)`$, then
  $`us \lesssim_{\mathbf a} vs`$.

*Proof.* (i) $`ws[j] = w[j]`$ for $`j \ne k`$, and $`ws[k]`$ is $`w[k]`$ with $`w_k`$ replaced by
the $`\le_r`$-smaller $`w_{k+1}`$, so $`ws[k] \le_r w[k]`$; by C3, $`ws \lesssim_{\mathbf a} w`$.
$`ws \to w`$ is an edge of $`\Gamma_n`$ of weight $`\omega(ws)`$, so $`\ell(ws,w) = 1`$ and
$`\mathrm{wt}(ws,w) = \omega(ws)`$ (C1), and
$`\ell_{\mathbf a}(w) - \ell_{\mathbf a}(ws) = 1`$ (C3).
(ii) By C3 only $`us[k] \le_r vs[k]`$ needs proof. As in Lemma 6(i),
$`u[j] \le_r v[j]`$ for $`j \in \{k-1,k,k+1\}`$ (trivially for $`j = 0, n`$). Let $`I`$ be an
initial segment of $`\le_r`$ and $`f_X = \#(X \cap I)`$. We need
$`f_{u[k-1]} + [u_{k+1}\in I] \ge f_{v[k-1]} + [v_{k+1} \in I]`$. This follows from
$`f_{u[k-1]} \ge f_{v[k-1]}`$ unless $`v_{k+1} \in I`$ and $`u_{k+1} \notin I`$. In that case
$`u_k \notin I`$ too, because $`u_k >_r u_{k+1}`$; so
$`f_{u[k-1]} = f_{u[k+1]} \ge f_{v[k+1]} \ge f_{v[k-1]} + 1`$. $`\square`$

## 3. The recurrence

**Proposition 8.** Let $`u \lesssim_{\mathbf a} v`$, $`k \in \mathrm{Des}_{\mathbf a}(v)`$,
$`s = s_k`$.

- (D) If $`k \in \mathrm{Des}_{\mathbf a}(u)`$: $`us \lesssim_{\mathbf a} vs`$,
  $`\ell(us,vs) = \ell(u,v)`$ and $`P_{u,v} = P_{us,vs}`$.
- (A) If $`k \in \mathrm{Asc}_{\mathbf a}(u)`$: $`u \lesssim_{\mathbf a} vs`$ and
  $`\ell(u,vs) = \ell(u,v) - 1`$. Moreover
  - (A1) if $`us \lesssim_{\mathbf a} vs`$: $`\ell(us,vs) = \ell(u,v) - 2`$ and
    $`P_{u,v} = P_{us,vs} + z\,P_{u,vs}`$;
  - (A2) if $`us \not\lesssim_{\mathbf a} vs`$: $`P_{u,v} = z\,P_{u,vs}`$.

*Proof.* Put $`r = a_k = a_{k+1}`$, $`d = \mathrm{wt}(u,v)`$, and use $`\prec, \prec'`$,
$`\omega`$, $`F`$, $`F'`$ for this $`k`$. By Lemma 3 and Lemma 5(a),

```math
P_{u,v} = F_{u,v}[d] + z\,F_{u,vs}[d - \omega(vs)]. \tag{1}
```

By Lemma 7(i), $`vs \lesssim_{\mathbf a} v`$, $`\mathrm{wt}(vs,v) = \omega(vs)`$,
$`\ell_{\mathbf a}(vs) = \ell_{\mathbf a}(v) - 1`$. By Lemma 6(i),(iii),
$`b(v)\alpha^\vee = \alpha^\vee - \omega(v) = \omega(vs)`$ and

```math
s\,d = d - \omega(vs) + b(u)\alpha^\vee. \tag{2}
```

**Case (D).** By Lemma 6(iii), $`b(u)\alpha^\vee = \alpha^\vee - \omega(u) = \omega(us)`$,
so

```math
s\,d = d - \omega(vs) + \omega(us). \tag{3}
```

$`us \lesssim_{\mathbf a} vs`$ by Lemma 7(ii), so $`\mathrm{wt}(us,vs) = s\,d`$ by Lemma
6(ii), and
$`\ell(us,vs) = \ell_{\mathbf a}(vs) - \ell_{\mathbf a}(us) = \ell_{\mathbf a}(v) - \ell_{\mathbf a}(u) = \ell(u,v)`$
by C3 and Lemma 7(i). Also $`us \lesssim_{\mathbf a} u \lesssim_{\mathbf a} v`$ (Lemma
7(i)), so $`u \in [us, v]`$ by C4 and

```math
\mu := \mathrm{wt}(us,v) = \mathrm{wt}(us,u) + \mathrm{wt}(u,v) = \omega(us) + d. \tag{4}
```

Lemma 3 for the pair $`(us, v)`$ says
$`\Gamma^{\prec}_{us,v}[\mu] = \Gamma^{\prec'}_{us,v}[\mu]`$. By Lemma 5(a) and (3), the
left side is $`F_{us,v}[d+\omega(us)] + z\,F_{us,vs}[s\,d]`$. By Lemma 5(b) the right side
is $`F'_{us,v}[d + \omega(us)] + z\,F'_{u,v}[d]`$, and by Lemma 5(c) and (3),
$`F'_{us,v}[d+\omega(us)] = F_{u,vs}[s\,d - \omega(us)] = F_{u,vs}[d - \omega(vs)]`$ and
$`F'_{u,v}[d] = F_{us,vs}[s\,d]`$. Cancelling $`z\,F_{us,vs}[s\,d]`$:

```math
F_{us,v}[d + \omega(us)] = F_{u,vs}[d - \omega(vs)]. \tag{5}
```

Finally, by Lemma 3, Lemma 5(b) and Lemma 5(c),
```math
P_{us,vs} = \Gamma^{\prec'}_{us,vs}[s\,d] = F'_{us,vs}[s\,d] + z\,F'_{u,vs}[s\,d - \omega(us)] = F_{u,v}[d] + z\,F_{us,v}[d + \omega(us)],
```
which equals $`P_{u,v}`$ by (5) and (1).

**Case (A).** By Lemma 6(iii), $`b(u)\alpha^\vee = -\omega(u)`$, so

```math
s\,d = d - \omega(vs) - \omega(u). \tag{6}
```

By C5, $`u \lesssim_{\mathbf a} vs`$ and $`us \lesssim_{\mathbf a} v`$. Since
$`u \lesssim_{\mathbf a} vs \lesssim_{\mathbf a} v`$, C4 gives $`vs \in [u,v]`$, so
$`\mathrm{wt}(u,vs) = d - \omega(vs)`$ and
$`\ell(u,vs) = \ell_{\mathbf a}(vs) - \ell_{\mathbf a}(u) = \ell(u,v) - 1`$. By Lemma 3
and Lemma 5(a),
$`P_{u,vs} = F_{u,vs}[d - \omega(vs)] + z\,F_{u,v}[d - \omega(vs) - \omega(v)]`$, and the
last term is $`F_{u,v}[d - \alpha^\vee] = 0`$ because no path from $`u`$ to $`v`$ has weight
below $`d`$ (Lemma 2). So

```math
P_{u,vs} = F_{u,vs}[d - \omega(vs)], \qquad P_{u,v} = F_{u,v}[d] + z\,P_{u,vs}. \tag{7}
```

*(A1)* Let $`us \lesssim_{\mathbf a} vs`$. Then $`\mathrm{wt}(us,vs) = s\,d`$ (Lemma 6(ii))
and $`\ell(us,vs) = (\ell_{\mathbf a}(v) - 1) - (\ell_{\mathbf a}(u)+1) = \ell(u,v) - 2`$
(Lemma 7(i) for $`v`$ and for $`us`$). By Lemma 3 and Lemma 5(b),(c),
```math
P_{us,vs} = F'_{us,vs}[s\,d] + z\,F'_{u,vs}[s\,d - \omega(us)] = F_{u,v}[d] + z\,F'_{u,vs}[s\,d - \omega(us)].
```
The last term is 0: a path counted by it, with the edge $`us \xrightarrow{\alpha} u`$
(weight $`\omega(us)`$) put in front, is a TBG path from $`us`$ to $`vs`$ of weight
$`s\,d = \mathrm{wt}(us,vs)`$, so $`u \in [us,vs]`$ by Lemma 2 and
$`us \lesssim_{\mathbf a} u`$ by C4; but $`u \lesssim_{\mathbf a} us`$ by Lemma 7(i)
(applied to $`us`$) and $`u \ne us`$. So $`P_{us,vs} = F_{u,v}[d]`$, and (7) gives (A1).

*(A2)* Let $`us \not\lesssim_{\mathbf a} vs`$. Then $`F_{u,v}[d] = 0`$: if $`p`$ is an
$`\alpha`$-free $`\prec`$-increasing path from $`u`$ to $`v`$ of weight $`d`$, then $`ps`$ (proof of
Lemma 5(c)) is a TBG path from $`us`$ to $`vs`$ of weight $`s\,d`$, and
$`u \xrightarrow{\alpha} us`$, then $`ps`$, then $`vs \xrightarrow{\alpha} v`$ is a TBG path
from $`u`$ to $`v`$ of weight $`\omega(u) + s\,d + \omega(vs) = d`$ by (6). On this path of
minimal weight $`us`$ comes before $`vs`$ (they are its second vertex and its last but
one, in general not consecutive). By Lemma 2, in its form for non-consecutive
vertices, $`us \preceq vs`$ in $`[u,v]`$, hence $`us \lesssim_{\mathbf a} vs`$ by (S), a
contradiction. So (7) gives (A2). $`\square`$

## 4. Proof of Theorem A

For $`u, v \in S_n`$ and $`\mathbf a \in [n]^n`$ put
```math
T(u,v,\mathbf a) := \begin{cases} q^{\ell(u,v)/2}\, P_{u,v}\!\left(q^{1/2} - q^{-1/2}\right) & \text{if } u \lesssim_{\mathbf a} v,\\ 0 & \text{otherwise,}\end{cases}
```
an element of $`\mathbb Z[q^{1/2}, q^{-1/2}]`$. With $`z = q^{1/2} - q^{-1/2}`$ we have
$`(q-1)q^{-1/2} = z`$.

**$`T`$ satisfies (1) to (4) of C7.**
(1) $`[u,u] = \{u\}`$, and the second vertex of a TBG path from $`u`$ to $`u`$ with at least
one edge is not $`u`$; so by Lemma 2 such a path does not have weight
$`\mathrm{wt}(u,u) = 0`$. Thus $`P_{u,u} = 1`$ (the empty path). (2) holds by definition. (3) Let $`u \lesssim_{\mathbf a} v`$,
$`i \in \mathrm{Des}_{\mathbf a}(v)`$, and apply Proposition 8 with $`k = i`$. In case (D),
$`T(us,vs,\mathbf a) = q^{\ell(u,v)/2}P_{us,vs} = T(u,v,\mathbf a)`$. In case (A),
$`(q-1)T(u,vs,\mathbf a) = (q-1)q^{(\ell(u,v)-1)/2}P_{u,vs} = q^{\ell(u,v)/2} z P_{u,vs}`$;
in (A1) $`q\,T(us,vs,\mathbf a) = q^{\ell(u,v)/2}P_{us,vs}`$ and in (A2)
$`T(us,vs,\mathbf a) = 0`$; in both the sum is $`q^{\ell(u,v)/2}P_{u,v}`$. (4) Let
$`u \lesssim_{\mathbf a} v`$, $`u \neq v`$ and $`\mathrm{Des}_{\mathbf a}(v) = \emptyset`$.
If $`\mathrm{Jump}_{\mathbf a}`$ were empty, then $`\mathbf a = (1,\dots,1)`$,
$`\ell_{\mathbf a}`$ is the ordinary length, $`v`$ has no descent, so $`v = \mathrm{id}`$ and
$`0 = \ell_{\mathbf a}(v) \ge \ell_{\mathbf a}(u)`$ by C3, so $`u = v`$. Hence
$`j := \min \mathrm{Jump}_{\mathbf a}`$ exists, $`a_1 = \dots = a_j`$, and
$`v_1 <_{a_1} \dots <_{a_1} v_j`$. The cyclic interval $`[a_1, a_{j+1})_c`$ is an initial
segment of $`\le_{a_1}`$, so the entries of $`v_1,\dots,v_j`$ lying in it come first: $`v`$ is
$`\mathbf a`$-flattenable (GGG Definition 3.29). By C6,
$`u \lesssim_{\mathrm{flatten}(\mathbf a)} v`$, and $`T(u,v,\mathrm{flatten}(\mathbf a))`$
is the same expression as $`T(u,v,\mathbf a)`$. (For $`u = v`$, (4) is $`1 = 1`$.)

**(1) to (4) determine the family.** Let $`R, R'`$ both satisfy (1) to (4). We show
$`R_{u,v,\mathbf a} = R'_{u,v,\mathbf a}`$ by induction on
$`(|\mathrm{Jump}_{\mathbf a}|, \ell_{\mathbf a}(v))`$ in lexicographic order. If $`u = v`$
or $`u \not\lesssim_{\mathbf a} v`$, use (1), (2). Otherwise, if
$`\mathrm{Des}_{\mathbf a}(v) \ne \emptyset`$, rule (3) for any $`i`$ in it expresses both
through values at $`(\cdot, vs_i, \mathbf a)`$, and
$`\ell_{\mathbf a}(vs_i) = \ell_{\mathbf a}(v) - 1`$ (Lemma 7(i)). If
$`\mathrm{Des}_{\mathbf a}(v) = \emptyset`$, then $`\mathrm{Jump}_{\mathbf a} \neq \emptyset`$
as shown above and rule (4) expresses both through
$`(u, v, \mathrm{flatten}(\mathbf a))`$, which has one jump fewer (C6). (The argument
needs rule (3) for one $`i`$ only, so it does not matter whether the family of C7 is
read as satisfying (3) for all $`i \in \mathrm{Des}_{\mathbf a}(v)`$ or for a chosen one.)

**Conclusion.** $`T = R`$, the family of C7. Given $`u, v`$, choose $`\mathbf a`$ with
$`u \lesssim_{\mathbf a} v`$ (C4). By C7,
$`R^{\mathrm{tilt,GGG}}_{u,v} = R_{u,v,\mathbf a} = q^{\ell(u,v)/2}P_{u,v}(q^{1/2}-q^{-1/2})`$.
By Lemma 3, $`P_{u,v} = \Gamma^{\gamma}_{u,v}[\mathrm{wt}(u,v)]`$ for the given $`\gamma`$,
and by Lemma 2 the paths counted are exactly the $`\gamma`$-increasing directed paths from
$`u`$ to $`v`$ in the tilted Bruhat interval graph. $`\blacksquare`$

## 5. Proof of Theorem B

(The Lean proof of Theorem B, since 6 December 2026, does not follow this section and does
not use C10; see the top of this file.)

Only one reflection order is needed from HY: the order $`\preceq_0`$ for which they prove
their Theorem 4.8 directly (C10). By C10 for $`\preceq_0`$,
$`R^{\mathrm{tilt}}_{u,v} = q^{\ell(u,v)/2}\sum_p (q^{1/2}-q^{-1/2})^{\ell(p)}`$ over
$`\preceq_0`$-increasing TBG paths of weight $`\mathrm{wt}(u,v)`$. HY's "label-increasing" allows
equal consecutive labels, but a path of weight $`\mathrm{wt}(u,v)`$ has no two equal
consecutive labels: it would contain $`w \to wt_\beta \to w`$, and
$`w \preceq wt_\beta \preceq w`$ with $`w \ne wt_\beta`$ is impossible in the poset
$`[u,v]`$ (Lemma 2). So the sum is $`P^{\preceq_0}_{u,v}(q^{1/2}-q^{-1/2})`$, which is
$`P_{u,v}(q^{1/2}-q^{-1/2})`$ by Lemma 3, and by the
conclusion of section 4 the right side is $`R^{\mathrm{tilt,GGG}}_{u,v}`$. $`\blacksquare`$

## 6. Programs

Python 3, no packages. Computations are evidence, not proof: they would catch a wrong
statement or a wrong sign, and they did not.

**First set**, in `scripts/`, written together with the proof. Outputs of 2026-11-29
are in `scripts/README.md`.

| Program | What it tests | Range | Failures |
|---|---|---|---|
| `tilt.py` | Theorems A and B as one statement: GGG's recurrences against the minimal-weight path sum | all pairs for $`n \le 6`$ (518,400 pairs at $`n=6`$); 60,480 pairs at $`n = 7`$ | 0 |
| `example.py` | the one pair HY computed ($`S_6`$, Example 4.16) | 1 pair | 0 |
| `steps.py` | each step: Lemma 1 (S0a), C3 rank (S0b), rule (4) (S0c, S0d), Lemma 6 (S0e, S0i, S0n, S0p), Lemma 7 (S0f, S0g, S0h), (4) (S0j), lengths (S0k, S0o), C5 (S0l), Lemma 4 (S1), Lemma 5 (S2a, S2b, S2c), Lemma 3 for the two orderings (S2d), (5) (S3D1), case D (S3D2), (7) (S3A0), case A1, case A2, Lemma 2 (S4) | $`n = 3, 4`$: every $`\mathbf a`$ and every ordering with a simple root last; $`n = 5`$: 150 random $`\mathbf a`$, 8 orderings | 0 |
| `lemmas.py` | (W); Lemma 3 for all reflection orderings; Claim 1 of Lemma 3 for weights up to 2; that the all-weights sum is order dependent | $`n = 3, 4`$ | 0 |

Two limits of `tilt.py`: in rule (3) it uses only the first $`i \in \mathrm{Des}_{\mathbf a}(v)`$,
and it uses only the lexicographic reflection ordering. `rv_main.py` below has neither
limit.

**Second set**, in `scripts/independent/`, written during the review from the
definitions in the two papers, before the first set was opened. Outputs of 2026-11-29
are in `logs/independent/`.

| Program | What it tests | Range | Failures |
|---|---|---|---|
| `rv_cited.py` | the cited statements C1 to C6 and (W), (S), each from its definition (18 statements) | $`n = 3, 4`$: every $`\mathbf a`$; $`n = 5`$: 201 sequences $`\mathbf a`$, 151,847 triples $`(u,v,\mathbf a)`$ | 0 |
| `rv_main.py` | Theorem A as a statement: GGG's recurrences, with every $`i \in \mathrm{Des}_{\mathbf a}(v)`$ tried and several $`\mathbf a`$, against the path sum in the interval graph built from the poset definition, for several reflection orderings | all pairs for $`n \le 5`$ (all 16 orderings at $`n = 4`$, 6 at $`n = 5`$); 4,000 random pairs at $`n = 6`$ | 0 |
| `rv_points.py` | **Theorem A from the definition**, going round C7: every flag of $`\mathbb F_q^n`$ is listed, the rank conditions of GGG Definition 4.1 are read off, and the point counts are compared with the path formula | $`n = 2`$: $`q = 2, 3`$; $`n = 3, 4`$: $`q = 2, 3, 5, 7`$, all triples $`(u,v,\mathbf a)`$; $`n = 5`$: $`q = 2`$, two $`\mathbf a`$ per pair | 0 |
| `rv_affine.py` | **Theorem B from the definition**, going round C10: HY's polynomial computed as a Kazhdan-Lusztig R-polynomial of the affine Weyl group by its defining recurrence (HY Definition 4.1), compared with the path formula | all pairs for $`n \le 4`$; 1,500 random pairs at $`n = 5`$; 150 at $`n = 6`$ | 0 |
| `rv_steps.py` | every step of sections 2 and 3: Lemmas 1 to 7, equations (1) to (7), the three cases and the three vanishing claims (36 statements), including the clause of Lemma 2 for non-consecutive vertices (test L2c), which the first set does not test on its own | $`n = 3, 4`$: every $`\mathbf a`$, every ordering with a simple root last; $`n = 5`$: 81 sequences $`\mathbf a`$, 8 orderings | 0 |
| `rv_ybe.py` | Claim 1 and Claim 2 of Lemma 3: the theorem of Brenti, Fomin and Postnikov as cited, its translation into marked paths, and the counts by length and weight | $`n = 3, 4`$, all reflection orderings | 0 |
| `rv_sanity.py` | that the tests can fail: four deliberate errors (an ordering that is not a reflection ordering; paths of every weight; inverse permutations on one side; rule (3) with its cases exchanged) | $`n = 4`$, 576 pairs | all four are caught (152, 336, 146 and 552 mismatches) |

`rv_sanity.py` also pins down the conventions: the one pair that both papers compute
(GGG Example 6.4, HY Example 4.16) comes out as printed, and comes out differently
with the inverse permutations.

**Third set**, in `scripts/second_review/`, written during the second review from the
definitions in the two papers, sharing nothing with the first two sets. Outputs of
2026-11-29 are in `logs/second_review/`.

| Program | What it tests | Range | Failures |
|---|---|---|---|
| `rv2_points.py` | **Theorem A from the definition**, going round every cited statement and the proof: the points of the variety over $`\mathbb F_p`$, counted flag by flag from the rank conditions of GGG Definition 4.1, against the path sum in the interval graph built from GGG Definition 2.16, for several reflection orderings | all pairs for $`n = 3`$ ($`p = 2, 3, 5, 7`$; both orderings) and $`n = 4`$ ($`p = 2, 3, 5, 7`$; all 16 orderings); all pairs for $`n = 5`$ with $`p = 2`$ and 6 orderings | 0 |
| `rv2_affine.py` | **Theorem B from the definition**: HY's polynomial computed as an affine Kazhdan-Lusztig R-polynomial (HY Definition 4.1), against the path sum; first the one pair HY computed themselves (HY Example 4.16) | all pairs for $`n = 3, 4`$; 400 random pairs at $`n = 5`$ | 0 |
| `rv2_lemmas.py` | Lemmas 1, 2, 6 and 7 as stated (Lemma 7(ii) for every $`v`$), the rank formula of C3 and the remark on lengths in C1 | $`n = 3, 4`$: every $`\mathbf a`$; $`n = 5`$: 60 random sequences $`\mathbf a`$ | 0 |

## 7. Remarks

- **What a reader has to trust.** For Theorem A: the theorems of GGG in C2 to C7 (a 90
  page preprint; the statements were checked against its TeX, and the second review
  read their proofs, GGG Theorem 3.3 only in outline), and the published C1, C8, C9.
  For Theorem B also HY Theorem 4.8, for the one reflection order of its proof. Not
  read by anyone here: Postnikov's proof of C1 (its last clause apart), Björner's proof
  of C8, the proof of C9, the classical facts under GGG Theorem 4.21 (GGG Proposition
  4.6 and Theorem 4.7), and HY Proposition 2.2 and Dyer's formula, on which the proof
  of C10 rests. The independence of the reflection ordering, which HY
  quote with "cf.", is proved here as Lemma 3 from the published Yang-Baxter theorem.
  (Since 6 December 2026 a reader can instead take the Lean proofs of both theorems,
  which use none of C1 to C10, only the definitions of GGG and HY; what remains to be
  trusted is that [`Statement.lean`](Statement.lean) says what GGG and HY say. From 4 to
  6 December 2026 the Lean check covered only the combinatorial core of Theorem A, and
  C7 still had to be trusted; until the evening of 6 December 2026 Theorem B needed C10
  and section 5. See the top of this file.)
- **Not proved here:** the combinatorial invariance conjecture for tilted intervals
  (GGG Conjecture 6.22), HY's geometric comparison conjecture, the other conjectures
  of GGG, and anything outside type A.
