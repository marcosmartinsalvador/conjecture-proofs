# Written proof

The same proof as in the Lean files, in words. [`code/verify.py`](code/verify.py) tests its steps on numbers and on small families.

**Theorem.** For every d there is a number N₀(d) such that every finite union-closed family with VC dimension at most d and at least N₀(d) members has an element in more than half of its members.

**Notation.** Logarithms are natural, e(t) = −t ln t with e(0) = 0, and h(t) = e(t) + e(1−t). F is a finite family of subsets of {1, …, n}; the elements may be in any order. A *law* is a probability on F. For a law μ, a *cell* at time i is the set of members with one given trace on {1, …, i−1}.
Its two halves are its members without i and its members with i; let a and b be their masses. The *share* of the cell is α = min(a, b)/(a+b), the chance of the rarer half. For a member x let α_i(x) be the share of its cell at time i.

## 1. The loss lemma

This section is about any family; unions play no part. Put g(a, b) = √(min(a, b)·(a+b)), let c_i(μ) be the sum of g(a, b) over the cells at time i, which is the mean of √α_i, and put K(μ) = c_1(μ)² + … + c_n(μ)².

**Lemma.** If F has VC dimension at most d, then K(μ) ≤ C_d for every law μ and every order of the elements, where C_d = 2^O(d²) depends only on d.

K is continuous on a simplex. Let μ be a law where it is largest, Φ = K(μ) and c = c(μ). The c_i are homogeneous of degree 1, so c_1(m)² + … + c_n(m)² ≤ Φ·(mass of m)² for every measure m on F.
A step from a cell into its half of mass a, the other half having mass b, *costs* D(a, b) = 3b/g(a, b), or 0 if g(a, b) = 0. The cost P(C) of a cell C at time t is the sum of c_i·D_i over the t−1 steps i < t that lead to it.

**(1) One split.** For 0 ≤ p ≤ a we have g(a, b) − g(a−p, b) ≤ p·D(a, b). The mean of D over the two halves of a cell is at most 6√α, because a·D(a, b) + b·D(b, a) = 6ab/g ≤ 6g. The mean of D² is at most 9. And c·D ≤ 12 whenever √α > c/4 and c ≥ 0, because D ≤ 3/√α.

**(2) A cheap cell looks like the whole family.** Let C be a cell at time t of mass p > 0, and for i ≥ t let b_i be the mean of √α_i over C. Then Σ_{i≥t} (b_i − c_i)² ≤ 2P(C).

*Proof.* Take all of C out of μ and call the rest μ′, of mass 1−p. By Cauchy and Schwarz Σ_i c_i·c_i(μ′) ≤ Φ(1−p), so Σ_i c_i·(c_i − c_i(μ′)) ≥ Φp. For i ≥ t each cell lies inside C or outside it, so c_i − c_i(μ′) = p·b_i. For i < t only the cell around C changes, and by (1) the difference is at most p·D_i.
Together P(C) + Σ_{i≥t} c_i·b_i ≥ Φ. As Σ b_i² ≤ Φ (take the part of μ on C) and Σ c_i² = Φ, the claim follows.

**(3) Dear cells carry little.** Let W = {t, …, s−1} be a window with R = Σ_W c_i² ≥ 1, and C a cell at time t with cost at most R. For x in C let P_i(x) be the cost of its cell at time i. Then the mean S over C of Σ_W c_i·√α_i·P_i is at most 620R².

*Proof.* Let Z_k be the sum of c_i·√α_i over the i ≥ k in W. By (2) and the inequality of the two means, the mean of Z_k over a cell at time k of cost P_k is at most 7R + P_k/12. Summation by parts gives Σ_W c_i·√α_i·P_i = P_t·Z_t + Σ_W c_i·D_i·Z_{i+1}.
Average over C, in each term first over the cell at time i+1, and use P_{i+1} = P_i + c_i·D_i and the means in (1). With z the mean of Z_t, S ≤ P(C)·z + 42R·z + S/2 + 3R/4. Since z ≤ 7R + R/12 and R ≥ 1, S ≤ 620R².

**(4) A common element.** Let C_1, …, C_M be cells at time t of positive mass and cost at most P, where P ≥ 1, and let W be a window from t with R = Σ_W c_i² ≥ 32M²P. Put H = 2480·M·R. Then there is one i in W such that every C_m contains a member x of positive mass with √α_i(x) > c_i/4 and P_i(x) ≤ H.

*Proof.* Otherwise each i in W is bad for some m: every x in C_m of positive mass has √α_i ≤ c_i/4 or P_i > H. Then b_i ≤ c_i/4 + (mean over C_m of √α_i·P_i)/H, where b_i is the mean of √α_i over C_m. So (3/4)c_i² ≤ c_i(c_i − b_i) + c_i·(mean of √α_i·P_i)/H, and here c_i(c_i − b_i) ≤ c_i²/(4M) + M(c_i − b_i)².
Add this up over the i that are bad for m, using (2) and (3): (3/4)Σ c_i² ≤ R/(4M) + 2MP + 620R²/H ≤ (9/16)R/M. Adding over m gives (3/4)R ≤ (9/16)R, a contradiction.

**(5) Rounds.** Start with the single cell F, so M = 1 and P = 1. Suppose that after k rounds there are M = 2^k cells at time t, of cost at most P, that show all traces on k elements. If the sum of c_i² over i ≥ t is at least 32M²P, take the shortest window from t with R ≥ 32M²P. As c_i ≤ 1, R ≤ 32M²P + 1.
The element i of (4) splits the M cells it finds into halves of positive mass, and by (1) each half costs at most H + 12. So the 2M halves show all traces on k+1 elements. After d+1 rounds a set of d+1 elements would be shattered. So some round k ≤ d finds too little left, and Φ is at most the sum of the windows used and 32M²P. Each round multiplies P by O(8^k), which gives Φ ≤ 2^O(d²). ∎

## 2. The entropy of a union loses only a constant

Let r(u, v) = (1−u)·e(v) + (1−v)·e(u) − e(u + v − uv). Then h((1−u)(1−v)) = (1−u)·h(v) + (1−v)·h(u) − r(u, v).

**Inequality.** r(u, v) ≤ 2 ln 2 · √(min(u, 1−u)·min(v, 1−v)).

*Proof.* With w = (1−u)v we have r ≤ e(u) + e(w) − e(u+w) = (u+w)·h(u/(u+w)) ≤ 2 ln 2 · √(uw), since h(p) ≤ 2 ln 2 · √(p(1−p)). This settles u, v ≤ 1/2. If u > 1/2, then uw ≤ (1−u)v settles v ≤ 1/2, and for v > 1/2 use r ≤ (1−v)·e(u) ≤ (1−v)(1−u); here (1−u)·e(v) ≤ e(u + v − uv) because s ↦ e(1 − s(1−v)) is concave and 0 at s = 0. The other case is symmetric.

(In Lean the constant is 4 in place of 2 ln 2.)

Let X and Y be independent, with laws μ and μ′ on F, any two laws. Let u_i(X) be the conditional probability of i ∈ X given X on 1, …, i−1, let a_i be the mean of h(u_i(X)), and define u′_i and a′_i in the same way from μ′. The sums of the a_i and of the a′_i are the entropies H(X) and H(Y).
Reveal X ∪ Y one element at a time. Knowing X and Y on 1, …, i−1 is more than knowing their union there, so H(X ∪ Y) is at least the sum of the means of h((1−u_i(X))(1−u′_i(Y))) (Gilmer 2022). By the inequality, by Cauchy and Schwarz and by the lemma, all the terms r together are at most C = 2 ln 2 · C_d. Hence

> (∗)  H(X ∪ Y) ≥ Σ_i [ P(i ∉ Y)·a_i + P(i ∉ X)·a′_i ] − C.

## 3. The theorem

Let F be union-closed with N members, L = ln N, and let μ be the uniform law on F. Suppose that every element i lies in a share m_i ≤ 1/2 of the members. Let a_i belong to μ, so that Σ a_i = L, and for x in F put φ(x) = Σ_{i∉x} a_i/L, a number between 0 and 1. The mean of φ over F is Σ (a_i/L)(1−m_i) ≥ 1/2.

**Many members have small φ.** Let ν be the law of X ∪ Y, where X and Y are independent and uniform on F. The union is in F, so H(ν) ≤ L, and (∗) gives Σ a_i(1−2m_i) ≤ C as well as H(ν) ≥ L − C. The mean of φ under ν is Σ (a_i/L)(1−m_i)². With 1−m_i = 1/2 + s_i and 0 ≤ s_i ≤ 1/2 this is at most 1/4 + C/L.
Let E be the set of the members with φ ≤ 3/8. If L ≥ 32C, Markov's inequality gives ν(E) ≥ 1/4. On the other hand L − C ≤ H(ν) ≤ ln 2 + L − ν(E)·ln(1/μ(E)). So μ(E) ≥ exp(−4(C+1)).

**On the others the mean of φ is at most about 1/2.** Let E′ be the rest of F, and suppose it is not empty. Use (∗) with X uniform on E′ and Y uniform on F. The union is again in F, so L ≥ (1/2)(L − ln(1/μ(E′))) + L·(mean of φ over E′) − C. So the mean of φ over E′ is at most 1/2 + (C + ln(1/μ(E′)))/L.

**Together.** 1/2 ≤ (3/8)μ(E) + (1/2)μ(E′) + (C+1)/L, so μ(E) ≤ 8(C+1)/L. This contradicts μ(E) ≥ exp(−4(C+1)) once L > 8(C+1)·exp(4(C+1)). ∎

So N₀(d) = exp(8(C+1)·exp(4(C+1))) will do, with C = 2^O(d²). No attempt was made to make it small.

## 4. Two other forms

**Picking out elements one at a time.** Suppose there are no d+1 elements such that each of them is the only one of the d+1 in some member. Then the VC dimension is at most d, because a shattered set of size d+1 has this property. So the theorem holds under this condition.

**Lattices.** Let 𝓛 be a finite lattice in which among any d+1 elements one lies below the join of some of the others (this is breadth at most d; it holds when no antichain has more than d elements). Give each y in 𝓛 the set of the join-irreducible elements that are not below y. These sets are different, they are closed under union (the union for y and z is the set for y ∧ z),
and a shattered set of d+1 join-irreducible elements would give d+1 elements none of which lies below the join of the others. So if 𝓛 has at least N₀(d) elements, some join-irreducible element lies below fewer than half of the elements of 𝓛.
