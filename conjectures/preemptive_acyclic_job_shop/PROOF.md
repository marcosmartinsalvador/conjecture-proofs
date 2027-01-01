# The argument in words

**Theorem.** There is a constant K such that every acyclic job shop, with total work at most C on each machine and at most D in each job, has a preemptive schedule of length at most K (C + D).

The Lean files follow these steps; their names are in brackets. The constants are b = 32, h = 18 and w = 32^18. Nothing was done to make them small: Lean proves K = 66 · 32^19.

**The tool** (`Signs.lean`, `Pull.lean`, `Cube.lean`, `Komlos.lean`). *Komlós theorem:* vectors of Euclidean length at most 1 have signs such that every coordinate of the signed sum is at most 101 in size. It follows that if each of finitely many items has
2^n options, each option a vector of length at most 1, then one option per item can be chosen so that every coordinate of the sum is within 101 n of its average over all options: halve the options n times.

## 1. From windows to a schedule (`Greedy.lean`)

The *class* of an operation is the least i with length ≤ 32^i, so 32^i ≤ 32 · length. Give an operation o of class i a start a(o) and the window [a(o), a(o) + 32^(i+18)). Suppose that

- the windows of a job follow one another, and
- for every machine m, every t and every x, the operations o on m with class(o) + 18 ≤ t and x ≤ a(o) < x + 2 · 32^t have Σ 32^class(o) ≤ 32^t.

Take the operations in order of class, small classes first, and give each one free steps in its own window. For an operation o of class i, put L = 32^(i+18). The operations already placed that can use steps of this window start less than L before or after a(o). By the
second condition with t = i + 18 they and o together use at most L steps. So there is room for o. This is a preemptive schedule, and it ends when the last window ends. What remains is to choose the starts.

## 2. Segments and room for delays (`Count.lean`, `Proof.lean`)

Delays are inserted at every time scale 32^u, u = 1, …, S. At scale u = n + 1 each job is cut into segments. For an operation o of the job let cnt_i(o) be the number of operations of class i up to and including o, and

    idx_n(o) = Σ_{i ≤ n − 18} floor( cnt_i(o) / 64^(n+1−i) ).

This never decreases along the job. Operations of a job with the same idx_n form a segment. A segment has at most 64^(n+1−i) operations of each class i ≤ n − 18. The starts are

    a(o) = (sum of the windows before o in the job) + Σ_n 64 · 32^n · idx_n(o) + Σ_n (d + d′) · 32^n,

where the digits d, d′ in {0, …, 31} are chosen once for every segment of every scale. A delay is less than 64 · 32^n, and that much room was left where the segment changes. So the windows of a job keep their order, whatever the digits are.

The room is cheap: by the definition of idx_n it is, in one job, at most Σ_i Σ_{n ≥ i+18} 64 · 32^n · cnt_i / 64^(n+1−i) = Σ_i cnt_i 32^i Σ 2^(−(n−i)) ≤ 32 D. The windows of a job have total length at most 32^19 D. The delays add at most 2 · 32^S.
S is the least number with 32^S ≥ 512 C + 32^19 D. So everything ends by O(C + D).

## 3. The digits, from coarse to fine (`Tent.lean`, `Dens.lean`, `Vector.lean`, `Step.lean`, `Starts.lean`)

Suppose the digits of all scales above u are chosen. Let A(o) be the position of o with these delays only, and let V be the sum of two independent uniform numbers in {0, …, 32^u − 1}. The *density* of class i on machine m at time x is

    r_u(m, i, x) = Σ_{o on m, class i} 32^i · P(A(o) + V = x).

**Averages are kept.** The first digits of the two uniform numbers are uniform, and what is left is uniform again. So r_u is the average of r_{u−1} over the 2^10 values of the digit pairs.

**Claim.** The digits can be chosen so that for all u, all m, all i ≤ u − 18 and all x

    r_u(m, i, x) ≤ C_i(m) / 32^S + 7154 · 2^−(u−i),

with C_i(m) the total 32^i of class i on m. For u = S this holds because P(V = v) ≤ 32^−S. Step from u to u − 1, with k = u − i ≥ 19:

*At multiples y of g = 32^u / 2^k.* A segment, for each choice of its two digits, gives a vector with coordinates (m, i, y): 2^k times its share of r_{u−1}(m, i, y). **A job uses a machine only once, so a coordinate comes from one operation only.**
Its entry is at most 2^k · 32^(1−k), and an operation meets at most 2^(k+1) values y. So the squared length is at most

    Σ_{k ≥ 19} 64^k · 2^(k+1) · (2^k · 32^(1−k))² = Σ_{k ≥ 19} 2048 · 2^−k ≤ 1.

The tool gives digits for all segments of all jobs at once with |r_{u−1} − r_u| ≤ 1010 · 2^−k at all these points.

*Between multiples of g.* P(V = v) changes by at most 32^(−2(u−1)) from one v to the next, and the operations that matter lie in a stretch of length 3 · 32^u, where their total 32^i is at most 6 · 32^u because r_u ≤ 1. So r_{u−1} changes by at most 6144 · 2^−k.

Together 7154 · 2^−k, and 7154 · 2^−k + 7154 · 2^−k is the bound of the claim for u − 1. The error of class i falls by a factor 2 with every scale away from i, so nothing adds up over the scales. This is the point where the local lemma loses.

**The second condition of step 1.** All later delays together are less than 2 · 32^t. So the operations with x ≤ a(o) < x + 2 · 32^t have their position at scale t in a stretch of length 4 · 32^t, and their total is at most

    8 · 32^t · Σ_{i ≤ t−18} r_t ≤ 8 · 32^t · (1/16 + 2 · 7154 / 2^18) < 0.94 · 32^t,

because Σ_i C_i(m) ≤ 32 C ≤ 32^S / 16.

## Where the hypotheses are used

*Acyclic:* only in the sentence in bold in step 3. *Preemption:* only in step 1. Without it the statement is false (Feige and Scheideler 1998).
