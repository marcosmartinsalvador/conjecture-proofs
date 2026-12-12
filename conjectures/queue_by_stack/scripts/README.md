# Test programs

Eight self-contained Python programs that test statements of [PROOF.md](../PROOF.md), and
steps of their proofs, on small cases. They use Python 3 with numpy; three of them also use
scipy (for adaptive quadrature). Each program starts with a docstring that names the
statements it tests and says how. Random choices use fixed seeds, so a rerun prints the same
numbers. The saved output of each program is in [output/](output/); the running times of the
saved run are in [output/timings.txt](output/timings.txt) (a 4-core machine that was also
running other jobs). Run any program with `python3 <name>.py` from this folder.

Statements are cited by the numbering of PROOF.md: Part I is Sections 1 to 3, Part II is
Sections 4 to 13.

**[part1_graphs.py](part1_graphs.py)** (Part I; 49 s; standard library only). Tests Lemmas 2.1
and 2.2 on all nodes of small trees, Lemma 2.4 for m = 1..10, Lemma 2.5 for every residue and
level with m = 1..8, and Lemma 2.3 on the graphs of Theorem A for m = 1..6 (64m random
residues, h = ⌈log₂(65m)⌉; up to 194370 vertices): the graph is simple, has
(2^(h+1) − 1)|B_m| vertices, and the order and colouring of Section 2.3 have no crossing in any
of the three colours. Two controls (odd depths not reversed; page colour equal to the colour
entering the leaf) produce crossings in all three colours. For Section 3 it builds smaller trees
of copies, takes 1500 vertex orders per instance with a valid queue assignment for each, and
checks Lemma 3.1 (a), (b), (c) and the constraints 1 to 4 for the Y and C of Lemma 3.2 (constraint 4
in the sharper form given by the proof); on three tiny trees it checks all valid queue
assignments with few queues (up to 5000 per order). There are no violations. The control that puts
every edge in one queue (not a queue layout) gives 1539 violations. It also checks the
arithmetic of Lemma 3.5. Last line: `All checks pass: True`.

**[odd_residues_example.py](odd_residues_example.py)** (shows that condition (1) is needed; 3 s).
If every residue is odd, take Y(x) = x for even x and Y(x) = n − x for odd x. This is already a
bijection onto {0, …, n − 1}, because n − x is odd for odd x, so no adjustment is needed. Take
the colourings C_s(x) = (x mod 2, [x ≤ s]), so K = 4. The program checks all four constraints of
Section 1 for every odd residue and m = 1..12, by brute force over all pairs for m ≤ 7. They hold,
and the support has at most 2·2^j pairs at level j. So no
bound in the style of Core can hold without a condition on the residues. For 384 random odd
residues with m = 6, max_k |E_i exp(2πik s_i/n)| = 1.0000 (at k = 32), so (1) fails. In this
instance the inequality of Proposition 7.3 fails as well: the ratio of its two sides is 3.8685
at a = 1, r = 3.

**[sec5_closed_forms.py](sec5_closed_forms.py)** (Section 5; 7 s; uses scipy). Compares the
closed formula (5.1) for the Hilbert transform of a step function with a numerical principal
value (maximum difference 1.4e-15), and the closed form (5.2) of the pairing with nested numerical
integration (4.1e-15). It checks the skew symmetry and dilation property of Lemma 5.1 and
Lemma 5.3: κ(k) against ∫ₖ^{k+1} H𝟙_[0,1) (7.1e-16), and J_W against the unit-cell average of H
on a random labelling (4.5e-13). It also checks Proposition 5.4 (5), and (1) and (3) for the
matrix (κ(i−j)): its largest singular value is 0.999995 for L = 2048 and stays below 1.

**[lemma5_2_jump_form.py](lemma5_2_jump_form.py)** (Lemma 5.2; 15 s; uses scipy). First it
checks the identity of Step 3 of the proof, Λ = Cald − π(T1 + T2). The entries of the commutator
term are computed in closed form and agree with two-dimensional quadrature to 1.9e-15. The
identity holds to 2.7e-11 on 200 random instances whose cells are at least 1e-6. With smaller
cells float64 cancellation spoils the closed form; a recomputation in extended precision showed
that this is rounding. Then it maximises Q = |Λ| / (‖h‖₄‖g‖₄‖b‖₂) over g, h and θ for five families
of partitions with N ≤ 1024 cells. The largest value found is 7.8920 (N = 1024, two-sided
geometric cells), and extended precision confirms it. Over N = 32, …, 1024 the best value grows
slowly: 7.3992, 7.5657, 7.6444, 7.7224, 7.7316, 7.8920. For comparison, C_J ≥ 2π cot(π/8) =
15.1690.

**[sec7_reflection.py](sec7_reflection.py)** (Section 7; 21 s). Uses instances with m = 6 and 7,
64m random residues satisfying (1) (spectral values 0.0896 and 0.0933), several rankings Y, and
colourings built to satisfy constraints 2 and 3. Lemma 7.1 holds in all 16128 + 9408 cases.
With (P, D_i) in place of (A, D_i) it fails in 6106 of 16128 cases, as the remark after
Proposition 7.3 says it may. The conjugation identity Z_i∘R_i = conj Z_i holds to 9.4e-14. The
least value of the quadratic form in Lemma 7.2, computed exactly, is 1.8209 and 1.8135 (the claim
is ≥ 1). It is 0.0000 without the condition Re E Z = 0 and for odd residues. The largest ratio in
Proposition 7.3 over all a < r is 0.3581 (the claim is ≤ 1).

**[sec8_entropy.py](sec8_entropy.py)** (Section 8; 29 s). Tests the bound (2), Lemmas 8.1, 8.2
and 8.3, the array bound (4), the cancellation bound (3a) and the recovery bound (3b), with the
constants of the text. Each bound is tested in the general form its proof gives, for m = 6..10
(or 1..9, or 6..9) and the rankings listed in its docstring. The parameters L and T of Section 4.2 need m ≥ 64, so they
are out of reach; (3a) is also tested in its stated form with L = 2 where m allows. There are no
violations in 9660 + 47102 + 56994 inequalities and 3000 random cases of Lemmas 8.1 and 8.2.
Largest ratios of the two sides: (2) 1.0000 (the bound is attained), (4) 0.9000, (3a) per
frequency 0.5000, (3a) summed 0.3607, (3a) with L = 2 0.180337, (3b) 0.180327.

**[lemma7_derivative.py](lemma7_derivative.py)** (Lemma (7) in Section 10; 2 s; uses scipy).
Compares the jump form (5.2) of B(p; u, v) with the cell form (1.0e-14). It compares the formula
for G′(t) in Section 10, and the decomposition T1 + T2 − Cald/π from Step 3 of Lemma 5.2, with
five-point finite differences in extended precision on 60 random instances,
including cells that appear, disappear or are jointly zero. The maximum relative errors are 4.4e-11
and 4.7e-11. With the sign of the commutator term flipped, the agreement fails in every instance
(smallest relative error 2.07e-01). The program also checks the inequality
Σ(p′_j − p_j)²/p_j(t) ≤ ‖p − p′‖₁/min(t, 1−t) on 20000 instances (largest ratio 0.9928) and the
value ∫₀¹ min(t, 1−t)^(−1/2) dt = 2√2.

**[lemma7_attack.py](lemma7_attack.py)** (Lemma (7); 99 s). Searches for pairs of partitions
that make R = sup_{u,v} |B(p) − B(p′)| / ‖p − p′‖₁^(1/2) large. It uses ten families, among them
the sublists of Proposition (9) (a list cut into classes, and the sublist of one colour), with
N ≤ 512 cells, plus a family with mass moved into the first cell for N ≤ 1024. Earlier runs of
this kind went to larger N; the sizes here were reduced to keep the running time short. The
supremum over u and v is approximated by alternating maximisation, which gives lower bounds. The
largest R found is 1.4791 (N = 256, sublist family). The best values for N = 32, …, 512 are 1.4441,
1.4377, 1.4753, 1.4791, 1.4580. In the first-cell family R grows slowly with N: from 0.2236 to
0.2639 for δ = 0.02 as N goes from 128 to 1024. For comparison, the constant of Lemma (7) is at
least 4√2 cot(π/8) = 13.6569.

**What these tests can and cannot show.** These programs test the statements of PROOF.md and
individual steps of their proofs on small cases. They are not a proof, and they add nothing to
the logical status of the result. Part I is checked in Lean, and the tests here only confirm the
same statements independently on small instances. For Part II a numerical test cannot prove a bound
that is uniform in the number of cells or in m. The searches for large ratios in Lemma 5.2 and
Lemma (7) only give lower bounds for the suprema, on the families tried, up to N = 1024 cells.
They find nothing near the constants of the text and slow growth with N, but they cannot exclude a
worse family or growth at larger N. The bounds of Section 8 are tested only in the forms that
small m allows, since the parameters of Section 4.2 need m ≥ 64. The three classical theorems C1,
C2 and C3 of Section 5.2 are taken from the literature and are not tested here, beyond the
closed-form identities that connect them to the statements of the text.
