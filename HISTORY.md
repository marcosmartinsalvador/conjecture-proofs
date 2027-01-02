# History

What was added, corrected or reclassified, newest first. Nothing is removed from this
file.

## 2027-01-02

- **New full resolution: [Monod's fixed-point property for cones is subexponential growth](conjectures/cone_fixed_point_growth/)** (Monod 2017, Problems 43 and 44). He asked for a finitely generated group of exponential growth with the property, and for two groups with the property whose product lacks it. There are none: a group has the property exactly if it is subexponential. That subexponential groups have it was known.
  Checked in Lean from start to finish (statement sha256 `295473a9573693cd`, proof sha256 `29d8d9a312c1fd77`, 9 files). It is seventh on the front page. The Tree Product Conjecture for linear growth stays there, 24th; [Di Battista and Frati's question on drawing trees in linear area](conjectures/tree_drawing_area/) moves to [the catalogue](CONTENTS.md#full-resolutions), where it is the first after the front page. Nothing about that result has changed.
- **New full resolution: [no linear treewidth or pathwidth sparsifiers of bounded degree](conjectures/subcubic_treewidth_sparsifier/)** (Amarilli's list of open questions, 2017). Does every graph have a subgraph of maximum degree 3 that keeps a constant fraction of the treewidth? No, and no other bound on the degrees helps. The same for pathwidth. On some graphs of arbitrarily large treewidth k the loss is at least of order √(log k); Chekuri and Chuzhoy (2015) proved that a power of log k is enough.
  Checked in Lean from start to finish (statement sha256 `e338adfa2506faa9`, proof sha256 `df791ac6b06faca2`, 7 files). It is seventh on the front page. The Tree Product Conjecture for linear growth stays there, 24th; the [stacks and queues question](conjectures/queue_by_stack/) of Heath, Leighton and Rosenberg moves to [the catalogue](CONTENTS.md#full-resolutions), where it is the first after the front page. Nothing about either result has changed.
- **Now checked in Lean from start to finish: [planar posets have bounded Boolean dimension](conjectures/boolean_dimension_planar/)** (Nešetřil and Pudlák 1989). The mark ‡ on the front page is gone. The bound is now 3922 instead of 17854, and the theorem of Blake, Micek and Trotter that the proof on paper used is proved here too, so nothing is taken from the literature.
  The labels of O(log n) bits for planar digraphs are in the Lean statement as well. The proof is a new, shorter one; the first one stays as `FIRST_PROOF.md` in the same folder. Statement sha256 `2eef465745a08ce4`, proof sha256 `26910d02a4b2929c`, 46 files.
- **Five results are archived on Zenodo:** [planar posets and Boolean dimension](conjectures/boolean_dimension_planar/) ([10.5281/zenodo.25907612](https://doi.org/10.5281/zenodo.25907612)), [almost disjoint triangles in space](conjectures/almost_disjoint_triangles/) ([10.5281/zenodo.25907939](https://doi.org/10.5281/zenodo.25907939)), [the shuffle-exchange conjecture](conjectures/shuffle_exchange/) ([10.5281/zenodo.25907949](https://doi.org/10.5281/zenodo.25907949)), [Dudeney's round table problem](conjectures/dudeney_round_table/) ([10.5281/zenodo.25907943](https://doi.org/10.5281/zenodo.25907943)) and [the Oberwolfach problem for any number of large tables](conjectures/oberwolfach_full/) ([10.5281/zenodo.25907945](https://doi.org/10.5281/zenodo.25907945)). Their pages, [the list of archived copies](docs/about.md) and `CITATION.cff` say so.

## 2027-01-01

- **Front page:** the Tree Product Conjecture for linear growth is back on it, 24th. [Dudeney's round table problem](conjectures/dudeney_round_table/) moves to [the catalogue](CONTENTS.md#full-resolutions), where it is the first after the front page. Nothing about either result has changed.
- **New full resolution, proved on paper: [planar posets have bounded Boolean dimension](conjectures/boolean_dimension_planar/)** (Nešetřil and Pudlák 1989). A fixed number of linear orders, with a rule for the bits they give, decides x < y in every finite poset with a planar cover graph. So planar digraphs have reachability labels of O(log n) bits; the best known had O(log² n).
  Not checked in Lean. It uses a published theorem of Blake, Micek and Trotter for the case of one minimal element. It is first on the front page, with the mark ‡ for a proof on paper; the Tree Product Conjecture for linear growth keeps its page and its row in [the catalogue](CONTENTS.md#full-resolutions).
- **New full resolution: [about n²/6 triangles fit on n points in space if any two share at most a corner](conjectures/almost_disjoint_triangles/)** (Kalai 1995; Pak 2026). For every n the largest number lies between n(n − 3)/6 and n(n − 1)/6. So the best constant, asked for by Pak on 23 December 2026, is 1/6; he had 1/12 with a proof.
  Checked in Lean from start to finish (statement sha256 `b5154849aad7d243`, proof sha256 `d7b6be678ff69642`, 7 files).
- **New: [job shops with pauses always have schedules of length O(congestion + dilation)](conjectures/preemptive_acyclic_job_shop/)** (Feige and Scheideler 1998; Rothvoß 2012). With C the largest load of a machine and D the longest job, a constant times C + D is always enough if work may be interrupted and no job uses a machine twice.
  Before, the bound was O(C + D · log log p), p the longest operation. The proof rests on the Komlós theorem of September 2026, which is proved here in Lean too.
  Checked in Lean from start to finish (statement sha256 `60688ab0809c2903`, proof sha256 `6f6c78cb622e365f`, 13 files).
- **New partial result: [closed surfaces of flat triangles with n vertices and genus about n²/24](conjectures/polyhedral_genus_half/)** (Ziegler 2004). For every m ≥ 2 there is one in R³, without self-intersections, with 12m vertices and genus 6m(m−1) + 1. Before, [about n²/36](conjectures/polyhedral_surface_genus/).
  Counting allows about n²/12, and the exact maximum stays open. Checked in Lean from start to finish (statement sha256 `a24d5c2481895b29`, proof sha256 `10a9dc31671130e4`, 15 files).
- **New partial result: [at least n/2 ordinary lines, for every n ≥ 5000](conjectures/dirac_motzkin_explicit/)** (Dirac 1951, Motzkin 1951). Every set of n ≥ 5000 points in the plane, not all on one line, has at least n/2 lines that pass through exactly two of the points.
  Green and Tao proved this in 2013 for all n above a constant that they did not compute; the number is what is new. The sizes 26 to 4999 stay open.
  Checked in Lean from start to finish (statement sha256 `84c3c535b1a601a3`, proof sha256 `332c7b343aae0f8a`, 31 files).
- **Order of the catalogue.** The job shop result is twentieth among the full resolutions. The Tree Product Conjecture moves up one place and stays on the front page; the queue-number and treewidth question keeps its page and its row in [the catalogue](CONTENTS.md#full-resolutions), and no longer has a place there. No result changed.

## 2026-12-31

- **New result: [sorting with nothing but perfect shuffles takes about log² n / log log n steps](conjectures/shuffle_sorting/)** (Knuth, *The Art of Computer Programming*, volume 3, exercise 5.3.4-47). If every step of a sorting network for n = 2^d items is one perfect shuffle followed by boxes on neighbouring registers, the fewest steps are, up to a constant factor, log² n / log log n.
  That so many are needed is a theorem of Plaxton and Suel (1992), who asked to close the gap. New is that so many are enough; the best network known had about (log² n)/2 steps (Batcher 1968). The constant is very large.
  Checked in Lean from start to finish (statement sha256 `71b51969203c4917`, proof sha256 `30000169081caf45`, 29 files).
- **New full resolution: [sorting in k rounds takes about n^(1+1/k)·(log n)^(1−1/k) comparisons](conjectures/round_sorting/), for every fixed k** (Häggkvist and Hell 1981; Alon, Azar and Vishkin 1986; Bollobás 1988). All comparisons of a round are asked at once, without coins.
  Both bounds are new for three or more rounds; for two rounds the lower bound is from 1986. Checked in Lean from start to finish (statement sha256 `2ce13fa5fa8b87cb`, proof sha256 `d1ec5e7dee4f2b4e`, 19 files).
- **New result: [finding the median in k rounds takes about n^(1+1/M)·(log n)^(1−1/M) comparisons, M = 2^k − 1](conjectures/round_selection/)** (Pippenger 1987; Alon and Azar 1988). For every fixed number k of rounds this is needed and enough, up to a constant factor, in the worst case and without coins. The two known bounds differed by a power of log n.
  Checked in Lean from start to finish (statement sha256 `b61c36c939f5b6fa`, proof sha256 `2dad58445b6acb4d`, 22 files).
- **New result: [the Klarner–Rivest upper bounds for polyominoes stay above the growth constant](conjectures/polyomino_upper_procedure/)** (Klarner and Rivest 1973; Chvátal, Klarner and Knuth 1972). They conjectured that the upper bounds λ_i from their twigs converge to the growth constant θ of polyominoes. They do not: from some i on, all of them are above one number that is larger than θ.
  The theorem gives no useful value for the gap. Checked in Lean from start to finish (statement sha256 `e31c9df1061d5825`, proof sha256 `55c1599dfac19ea6`, 10 files).
- **New result: [the Boyer-Moore automaton can have exponentially many states](conjectures/boyer_moore_automaton/)** (Knuth, Morris and Pratt 1977). For every m ≥ 25 some pattern of m letters over two letters gives at least 2^(⌊(m − 25)/16⌋ + 1) states. The paper of 1977 left open whether the largest number of states is exponential in m; later authors called it unknown whether it is polynomial.
  Checked in Lean from start to finish (statement sha256 `85320a2ca06e58db`, proof sha256 `5a8dd2faa94ea511`, 5 files).
- **New partial result: [a blind robot crosses unknown ground with an n^o(1) detour](conjectures/robot_wall_problem/)** (Berman, Blum, Fiat, Karloff, Rosén and Saks 1996). A robot that tosses coins and feels boxes only by bumping into them reaches a wall at distance n with an expected walk of at most exp(C·√(log n · log log n)) times the shortest route. Before, O(n^(4/9) log n).
  So no lower bound nᶜ with c > 0 holds, one of the two possibilities named in 1996. Whether a power of log n is enough stays open.
  Checked in Lean from start to finish (statement sha256 `7df5f354f278ff25`, proof sha256 `a4f54b7b7b0eaa0d`, 13 files).
- **New partial result: [a blind robot needs more than (log n)^c for every c < 2](conjectures/robot_wall_lower_bound/)** (Berman, Blum, Fiat, Karloff, Rosén and Saks 1996). For every c < 2 and every C, no robot that tosses coins and feels boxes only by touching them reaches a wall at distance n within C·(log n)ᶜ times the shortest route when n is large. Before, order log log n.
  So O(log n), the other possibility named in 1996, does not hold either. Whether a power of log n is enough stays open.
  Checked in Lean from start to finish (statement sha256 `5a2dfa2a4e94390d`, proof sha256 `0d2981eef287ffe5`, 30 files).
- **New partial result: [balancing k orders at once needs more than √k + log n](conjectures/permutation_discrepancy/)** (Spencer, Srinivasan and Tetali 2001; Bansal and Nikolov 2026). For all 3 ≤ k ≤ n some k orders of n things force, in every colouring with +1 and −1, an initial sum of order √(k(1 + log(n/k))) in one of the orders.
  So the known bound O(√k·log n) cannot be improved to O(√k + log n), which the survey of Bansal and Nikolov left open. The exact order stays open.
  Checked in Lean from start to finish (statement sha256 `1c79d96a641acbd1`, proof sha256 `9f1d04a5b167d71c`, 6 files).
- **New partial result: [the dimension of a product of two orders can be almost as small as one factor's](conjectures/product_dimension/)** (Kelly and Trotter 1982; Dong and Wang 2026). For every ε > 0 there are orders of large dimension with dim(P × Q) ≤ (1 + ε) · min(dim P, dim Q). It follows up on Dong and Wang, who were first to disprove the conjecture of Kelly and Trotter.
  Checked in Lean from start to finish (statement sha256 `9f4729bfd3e0f955`, proof sha256 `a956e46b46570065`, 7 files).
- **The Tree Product Conjecture stays on the front page.** It moves up to the last of the 24 places there. The results that no longer fit keep their pages and their rows in [the catalogue](CONTENTS.md#full-resolutions). No result changed.

## 2026-12-30

- **New partial result: [electing a leader from registers takes more and more steps](conjectures/leader_election_registers/)** (Giakkoupis and Woelfel 2019; Alistarh and Ellen 2026). Against a strong adaptive adversary, no constant bounds the expected max-step complexity of leader election from read/write registers, whatever the algorithm.
  No lower bound that grows with the number of processes was known. The theorem has no rate, and whether the tournament's O(log N) of 1992 is best possible stays open.
  Checked in Lean from start to finish (statement sha256 `631da6251943f847`, proof sha256 `1eaba356350bd341`, 18 files).

## 2026-12-28

- **New: [the Lean proof of the paper with David R. Wood](conjectures/queue_paper/)** on queue-number, stack-number and treewidth. It follows the paper step by step, with the known results it uses. It is not counted as a separate result: the two questions have their own pages, [queue-number and stack-number](conjectures/queue_by_stack/) and [queue-number and treewidth](conjectures/queue_quadratic/).
  Checked in Lean from start to finish (statement sha256 `33ef8842a0b928d7`, proof sha256 `3eef3c5bcabe5b79`, 17 files).
- **New partial result: [the firing squad needs at least five states, at any speed](conjectures/firing_squad_fewest_states/)** (Myhill 1957). No cellular automaton with four states, the firing state included, makes every line of n ≥ 2 cells fire at once, however long it takes. Before, four states were excluded only for the shortest time (Balzer 1967, Sanders 1994).
  With Mazoyer's six states the smallest number is 5 or 6; five stay open. **Proved on paper with a complete computer search of 1.92 million million cases, not checked in Lean.** It is now the only result here with no Lean proof at all.

## 2026-12-26

- **Chess on an endless board: Bolan and Tsevas had a proof earlier.** Their [preprint](https://github.com/mjtb49/ChessMinskyWebsite), public since today, has a different construction and also proves the second half of the conjecture. [The page](conjectures/infinite_chess_undecidable/) says so now.
- **Chess on an endless board is archived on Zenodo** ([10.5281/zenodo.25661266](https://doi.org/10.5281/zenodo.25661266)). Its page, [the list of archived copies](docs/about.md) and `CITATION.cff` say so.
- **New partial result: [Sylvester's schoolgirls, every size except possibly at most 14,326](conjectures/large_sets_kirkman/)** (1850). For every v ≡ 3 mod 6, except possibly for at most 14,326 values, all at most 5,103,495, there is a large set of Kirkman triple systems: v − 2 timetables for v schoolgirls that together use every group of three exactly once.
  That all large v work was known without a number (Keevash 2018), and so was every v below 200. The question for every v stays open.
  Checked in Lean from start to finish (statement sha256 `e9d800973ff6fbca`, proof sha256 `cccf89c830f3970e`, 77 files). The second checker, nanoda, accepted it too. The time limit of the check on GitHub is now four hours, because this proof alone needs about an hour.

## 2026-12-25

- **The front page now names 24 full resolutions**, the first ones in the order of the catalogue. The other nine keep their pages and their rows in [the catalogue](CONTENTS.md#full-resolutions). The Tree Product Conjecture and the Oberwolfach problem with three tables changed places in the order. No result changed.
- **New result: [Chess on an endless board is undecidable](conjectures/infinite_chess_undecidable/)** (Stanley 2010). No algorithm takes a position of finitely many ordinary pieces on Z × Z, with White to move, and tells whether White can force checkmate. This is the first half of a conjecture of Brumleve, Hamkins and Schlicht (2012); the second half, that the question is "not even arithmetic", stays open.
  With a limit on the number of moves the question can be decided (the same authors, 2012). The plan of the proof is close to a sketch by Itai Bar-Natan (2014); the positions were missing.
  Checked in Lean from start to finish (statement sha256 `25b45b2e9849f9df`, proof sha256 `6aacf0b5cd10d2b6`, 303 files). GitHub only compiles this proof, because the checker takes too long for it there; `.github/workflows/lean.yml` and the notes in `docs/` say so.
- **Pósa's conjecture and Heawood's empire problem are archived on Zenodo** ([10.5281/zenodo.25627983](https://doi.org/10.5281/zenodo.25627983) and [10.5281/zenodo.25628071](https://doi.org/10.5281/zenodo.25628071)). Their pages, [the list of archived copies](docs/about.md) and `CITATION.cff` say so.
- **New result: [Heawood's empire problem on every closed surface](conjectures/heawood_empire/)** (1890). On every closed surface, and for every m ≥ 2, there is a map in which H(χ, m) empires of at most m countries each all border one another, so Heawood's number of colours cannot be lowered.
  It was known for the globe, the projective plane, the ring and the Klein bottle, and for 6 of the 36 classes of all other surfaces (Jackson and Ringel 1985). That this many colours are always enough is Heawood's own theorem and is not part of the Lean statement.
  Checked in Lean from start to finish (statement sha256 `d7db4f3b9e0daf29`, proof sha256 `278b0679c7b6c822`, 372 files). GitHub only compiles this proof, because the checker takes too long for it there; `.github/workflows/lean.yml` and the notes in `docs/` say so.
- **New result: [Pósa's conjecture on the square of a Hamiltonian cycle, for every n](conjectures/posa_square_cycle/)** (1962). Every graph on n ≥ 3 vertices in which every vertex has at least 2n/3 neighbours contains the square of a Hamiltonian cycle.
  It was known for all large n (Komlós, Sárközy and Szemerédi 1996), and for n ≥ 2·10⁸ (Châu, DeBiasio and Kierstead 2011). The proof here is elementary: one argument for n ≥ 33 and a finite check below that.
  Checked in Lean from start to finish (statement sha256 `ef442ca4dafe311b`, proof sha256 `50e1fc0baecf06e7`, 228 files). GitHub only compiles this proof, because the checker takes too long for it there; `.github/workflows/lean.yml` and the notes in `docs/` say so.
- **Added: [Ethernet's waiting rule is stable at load 1/(200 ln(n + 1))](conjectures/ethernet_backoff_stability/)**, a partial result. With n stations that have queues, binary exponential backoff is stable at every total arrival rate up to 1/(200 ln(n + 1)). Al-Ammal, Goldberg and MacKenzie (2001) had about n^(−0.75) for large n and named improving it as an open problem.
  Their main question, one constant rate for every n, stays open. Checked in Lean from start to finish (statement sha256 `5cf6606ce21d999c`, proof sha256 `9c6e252d982c9f1f`, 7 files).

## 2026-12-24

- **Now both halves: [Eppinger's conjecture on symmetric deletions in search trees](conjectures/hibbard_deletion_coin/)** (1983). Until now this page had the first half, that the average depth of a key stays of order log n, and the second half was listed as open below.
  Now this is proved too: after n³ or more random updates the average depth is at most 94% of that of a fresh random tree, for large n, by turns and with a coin, when the side counts at every deletion, as in Eppinger's program. For the textbook rule only the first half is proved.
  Checked in Lean from start to finish (statement sha256 `42f9929822dece0b`, proof sha256 `3831e2fbe1b40004`, 114 files). The page has a new title.
- **Now checked in Lean in full: [monotone graph properties need (3/8 − o(1)) n² questions](conjectures/evasiveness_general_bound/).** The one theorem that the claim assumed, Oliver's fixed point theorem (1975) in the form of Kahn, Saks and Sturtevant (1984), is now proved in Lean for the groups the proof uses,
  with the open Lean code of Left to Solve (GitHub users IvanWest33 and Semyazi, Apache License 2.0), copied with credit and their licence. The claim no longer has a hypothesis (statement sha256 `42c65af9dca62835`, proof sha256 `0757a97b44d27074`, 34 files). The label changes from partly machine-checked to Lean.
- **New partial result: [two cycles of length k + 1 that share three to six vertices](conjectures/winter_cycles_six/)**, a step towards Kotzig's conjecture of 1974 on graphs with exactly one path of length k between any two vertices, which stays open for k ≥ 21.
  Two cycles of length k + 1 with no common edge and 3 to 6 common vertices give two different paths of length k with the same ends (Winter's conjecture of 2016 for these sizes). Sizes 3 and 4 are Winter's; Kotzig announced 5 and 6 in 1983, and we found no printed proof.
  Checked in Lean from start to finish, a case check of 558,305 cases included (statement sha256 `7a663f58cafbf4e5`, proof sha256 `85751edd6bead697`, 36 files).
- **New result: [planar networks have grid layouts of area O(n log n)](conjectures/planar_layout_area/)**, the question of Leighton (1981) and problem 1 of Bhatt and Leighton (1984). Every planar graph with n nodes of degree at most 4 can be laid out on the square grid,
  wires crossing but never sharing a piece of a line, in area O(n log n). The best bound before was n log² n (Leiserson 1980, Valiant 1981); Leighton's tree of meshes shows that n log n is the right order.
  Checked in Lean from start to finish (statement sha256 `fbcea4bbe626fc5f`, proof sha256 `9b6d9f88af9b2af8`, 101 files).
- **New partial result: [monotone graph properties need (3/8 − o(1)) n² questions](conjectures/evasiveness_general_bound/)**, a step towards the Aanderaa–Karp–Rosenberg evasiveness conjecture (1973), which stays open.
  Every nontrivial monotone property of graphs on n vertices needs that many questions "is this pair an edge?" in the worst case; the best general bound before was n²/3 − o(n²) (Scheidweiler and Triesch 2013).
  Checked in Lean, assuming one published theorem that Mathlib does not have, Oliver's fixed point theorem (1975) in the form of Kahn, Saks and Sturtevant (1984) (statement sha256 `9474f576a23fb7ff`, proof sha256 `0757a97b44d27074`, 26 files). So it is listed as partly machine-checked.
- **New partial result: [six perfect matchings for cubic graphs on simple surfaces](conjectures/berge_fulkerson_surfaces/)**, a step towards the conjecture of Berge and Fulkerson (1971), which stays open.
  Every connected cubic graph without bridges on the sphere, the projective plane, the torus or the Klein bottle has six perfect matchings that contain every edge exactly twice, and on any other closed surface a smallest counterexample has at most 120·|χ| vertices.
  The sphere, the projective plane and in effect the torus follow from earlier work with the four colour theorem and its extensions; the proof here uses none of it.
  Checked in Lean from start to finish (statement sha256 `d7265ed3eba0c0d3`, proof sha256 `a28d0c78e3f48165`, 68 files).
- **Now a full answer: [deleting from both sides in search trees](conjectures/hibbard_deletion_coin/)**, the question in Culberson's thesis (1986). Until now this page covered a coin toss between the next larger and the next smaller key, and taking turns was listed as open below.
  Now taking turns, the main version in Eppinger's tests (1983) and the one that Culberson calls not yet proven, is proved too: the average depth of a key stays of order log n after any number of random updates, for Hibbard's rule and for the textbook rule. Eppinger's sharper guess, a smaller constant than for a fresh random tree, stays open.
  Checked in Lean from start to finish (statement sha256 `81ed3b1882fd94f4`, proof sha256 `70863f7d6908bd58`, 74 files). The page has a new title, and the title of Culberson's thesis is corrected on it.
- **Extended: [a coin toss in Hibbard's deletion](conjectures/hibbard_deletion_coin/)** now covers the textbook rule too, which was listed as open below: the coin counts only for keys with two subtrees, and an only subtree moves up (Culberson and Munro 1990).
  The average depth of a key stays of order log n for both rules, after any number of random updates. Still open: that it stays below that of a fresh random tree, and taking turns in place of a coin.
  Checked in Lean from start to finish (statement sha256 `0957a73f5e058b1f`, proof sha256 `7a04787e02c39618`, 71 files).
- **[Berge's strong path partition conjecture](conjectures/berge_side_arcs/): a stronger partial theorem.** It now holds whenever at most one path of the partition has more than k + 1 vertices, so for every k with 2k + 4 > |V|; the version of the same day needed at most one path with k or more vertices, so k > |V|/2. The conjecture itself stays open.
  Checked in Lean from start to finish (statement sha256 `575cb13b6ab6223d`, proof sha256 `b36fcaf46f85ed83`, 8 files). The page has a new title and a new test program.
- **New partial result: [Razborov's theorem on short directed cycles, for every length](conjectures/short_cycles_forbidden_patterns/)**, a step towards the conjecture of Caccetta and Häggkvist (1978), which stays open.
  The conjecture holds, for every cycle length, for digraphs with no induced in-pendant, out-pendant or quasi-cycle; in-fan or squared path can take the place of the out-pendant. Razborov (2012) proved it for triangles. This answers a question of Bai (2014) and contains a theorem of Lichiardopol (2013).
  Checked in Lean from start to finish (statement sha256 `c86e25a275735ef2`, proof sha256 `1db37e2db75eeb1e`, 6 files).
- **New partial result: [Frankl's conjecture for families that are large compared with their VC dimension](conjectures/union_closed_loglog/)**, a step towards the union-closed sets conjecture (1979), which stays open.
  There is a constant K such that every union-closed family of VC dimension at most d with at least exp(exp(K(d+1)ln(d+2))) sets has an element in more than half of its sets. In the same way for lattices of breadth at most d.
  It contains [the result of the same day for each fixed d](conjectures/union_closed_bounded_vc/), by another proof: d may now grow with the family, and the bound on the size has two exponentials instead of three. The two earlier pages are now listed under this one.
  Checked in Lean from start to finish (statement sha256 `a6b3a7b0678ad5b9`, proof sha256 `9fdd18163f7f01e9`, 17 files).
- **New partial result: [Hoffman's packing problem with one longer side](conjectures/hoffman_one_long/)**, a case of the question of Hoffman (1978), which stays open in general.
  For every n and 0 < a ≤ b, nⁿ boxes with n − 1 sides equal to a and one side equal to b fit in the n-dimensional cube of side (n − 1)a + b. A short rule says where each box goes. For all sides at once a packing was known only for n = 2ⁱ3ʲ.
  Checked in Lean from start to finish (statement sha256 `d3b7e6db84f58625`, proof sha256 `2e3584ef8e245eab`, 3 files).
- **[Squares of side 1/2, 1/3, 1/4, ... fill a rectangle](conjectures/meir_moser_squares/) is now checked in Lean from start to finish**, the first 8.6 thousand million squares included (statement sha256 `0081a12461495058`, proof sha256 `613d069b530ea49b`, 166 files).
  The answer itself stays a known result: Letian Cheng was the first to post it. The page is written anew around the Lean proof, which has a shorter start and another rectangle; the proof on paper of the same morning is kept in `first_version/`.
  GitHub only compiles this proof, because the checker takes too long for it there; `.github/workflows/lean.yml` and the notes in `docs/` say so.
- **New partial result: [minimum in- and out-degree n/4 forces a directed cycle of length at most 4](conjectures/semidegree_short_cycles/)**, a step towards the conjecture of Caccetta and Häggkvist (1978), which stays open.
  With all degrees equal it is the case of girth 5 of the conjecture of Behzad, Chartrand and Wall (1970). Behind it is a theorem on the vertices within j + 1 steps of a vertex, for every j, that contains Seymour's second neighbourhood conjecture (OpenAI 2026) as the case j = 1.
  Checked in Lean from start to finish (statement sha256 `4f1e681a939f0a93`, proof sha256 `337789ebe3fdb258`, 9 files).
- **New partial result: [Berge's strong path partition conjecture for k above half the number of vertices](conjectures/berge_side_arcs/)**, a case of the conjecture of Berge (1982), which stays open in general.
  Every k-optimal path partition of a digraph on fewer than 2k vertices has k disjoint stable sets that meet each path p min(|p|, k) times. The same holds for every k when no directed cycle has side arcs into two different long paths.
  Checked in Lean from start to finish (statement sha256 `0d244bf7b0d0bc10`, proof sha256 `af7caafa06555f60`, 8 files).
- **New partial result: [Frankl's conjecture for large union-closed families of bounded VC dimension](conjectures/union_closed_bounded_vc/)**, a step towards the union-closed sets conjecture (1979), which stays open.
  For every d there is N₀(d) such that every union-closed family of at least N₀(d) sets with VC dimension at most d has an element in more than half of its sets. In the same way, every large enough lattice of breadth at most d has a join-irreducible element below fewer than half of its elements.
  It goes beyond [the result of the same day on small VC dimension](conjectures/union_closed_vc_dimension/), whose share only tends to one half; that page keeps its explicit bound and is now listed under this one.
  Checked in Lean from start to finish (statement sha256 `8d14564df2fa7fed`, proof sha256 `8d48419defb184c9`, 15 files).
- **Simple symmetric Venn diagrams is archived on Zenodo too** ([10.5281/zenodo.25608250](https://doi.org/10.5281/zenodo.25608250)), with the
  folder as it stood at commit `d5a09e4` and what is needed to re-run the checker. Nothing about the result changed.
- **New result: [simple symmetric Venn diagrams for every prime](conjectures/simple_symmetric_venn/)**, the open problem of Ruskey and Weston (2005) and of Ruskey, Savage and Wagon (2006). For every prime n there is a Venn diagram of n curves with n-fold rotational symmetry in which at most two curves meet in a point.
  Such diagrams were known for the primes up to 23 only, one at a time; symmetric ones with many curves through a point were known for all primes (Griggs, Killian and Savage 2004). With pictures for 7 and 11 curves and a program that builds and checks the diagram for any prime.
  Checked in Lean from start to finish (statement sha256 `09561ded07aa07e9`, proof sha256 `2d17d78bae390b56`, 15 files).
- **New partial result: [union-closed families of small VC dimension](conjectures/union_closed_vc_dimension/)**, a step towards Frankl's union-closed sets conjecture (1979), which stays open.
  In a union-closed family of N sets with VC dimension d, some element lies in at least (1/2 − 5(d/ln N)(1 + ln(ln N/d)))·N of the sets, so the share tends to one half for each fixed d. For d ≤ 2 exactly one half was known (Wu and Peng, December 2026).
  Checked in Lean from start to finish (statement sha256 `5e8057c5e8c906bd`, proof sha256 `f9447625d2ba9e0e`, 8 files).
- **New partial result: [short directed cycles when there is no transitive triangle](conjectures/grzesik_transitive_triangle/)**, the case k = 1 of a conjecture of Grzesik (2017) that would imply the conjecture of Caccetta and Häggkvist (1978).
  An oriented graph on n vertices with no directed cycle of length at most l and no transitive triangle has a vertex of out-degree at most n/(l+1), for every l. The cases k ≥ 2 stay open, except k = 2, l = 3 (Grzesik).
  Checked in Lean from start to finish (statement sha256 `49f2b1a00472b954`, proof sha256 `19edd03ee8343293`, 7 files).
- **New result: [a coin toss in Hibbard's deletion](conjectures/hibbard_deletion_coin/)**, a partial result on a conjecture of Eppinger (1983). Insert n random keys in a binary search tree, then any number of times delete a random key and insert a new random key.
  If a fair coin decides at each deletion between the next larger and the next smaller key, the average depth of a key stays of order log n; with always the next larger key it grows to order √n ([the page on that rule](conjectures/hibbard_deletion/) now links here).
  Still open: that the depth stays below that of a fresh random tree, taking turns in place of a coin, and the variant with a coin only for two nonempty subtrees.
  Checked in Lean from start to finish (statement sha256 `5a9ac86abd5dd645`, proof sha256 `50a85554f564ad0a`, 35 files).
- **Polyhedral surfaces of high genus is archived on Zenodo too** ([10.5281/zenodo.25605824](https://doi.org/10.5281/zenodo.25605824)), with the
  folder as it stood at commit `3bc5529` and what is needed to re-run the checker. Nothing about the result changed.
- **New page, a known result: [squares of side 1/2, 1/3, 1/4, ... fill a rectangle](conjectures/meir_moser_squares/)**, the question of Meir and Moser (1968). There is a rectangle of area π²/6 − 1 that holds one square of side 1/n for every
  n ≥ 2 without overlaps. Letian Cheng was the first to post an answer, on the same day; the proof here was found independently. Both use the method that settled the twin question for rectangles 1/n × 1/(n+1) on 12 December 2026.
  A proof on paper with a computed start, not checked in Lean yet.
- **New result: [Hibbard's deletion in search trees](conjectures/hibbard_deletion/)**, the conjecture of Culberson and Munro (1990) on the deletion rule of Hibbard (1962). Insert n random keys in a binary search tree, then n² or more times delete a random key and insert a new random key:
  the average depth of a key is then of order √n, for Hibbard's rule and for the textbook variant. Culberson and Munro had this for updates that put back the deleted key. What a coin toss between the next larger and the next smaller key does stays open.
  Checked in Lean from start to finish (statement sha256 `a373635d8c340d4f`, proof sha256 `87b733e307a490c1`, 23 files).
- **New result: [polyhedral surfaces of high genus](conjectures/polyhedral_surface_genus/)**, the question of Ziegler (2004) on the largest genus of a surface of flat triangles in space with n vertices. For every m there is one with 6m vertices and genus (m−1)²,
  so the right order is n²; the record since McMullen, Schulz and Wills (1983) was n log n. The proof starts from an array of triangles of I. Pak (23 December 2026). The exact maximum stays open.
  Checked in Lean from start to finish (statement sha256 `2280227f9da92114`, proof sha256 `2633ba234fffec0c`, 8 files).
- **New result: [pages of a book for K_{n,n}](conjectures/complete_bipartite_pages/)**, a partial result. For large n, K_{n,n} has a book embedding with at most (2 − √2 + ε)·n
  pages, about 0.586 n; the best bound before was ⌊2n/3⌋ + 1 (Enomoto, Nakamigawa and Ota 1997). The exact number, a question of Bernhart and Kainen (1979), stays open.
  Checked in Lean from start to finish (statement sha256 `9215f098ad12ca3f`, proof sha256 `44828ea807c8b4b2`, 8 files).
- **New result: [draws by pairing in tic-tac-toe](conjectures/hales_jewett_pairing/)**, the tic-tac-toe conjecture of Hales and Jewett (1963) in its strong form (Golomb and Hales 2002; Beck 2008, Open Problem 34.1). On the board of side n in d dimensions,
  every winning line can be given two cells of its own exactly when there are at least twice as many cells as winning lines, and then the second player can draw. R. Schroeppel had this for n ≥ 3d; new are the boards from about 2.885d up to there.
  Checked in Lean from start to finish (statement sha256 `944c086600c41e1a`, proof sha256 `0a23b7e13e38c675`, 6 files).
- **New partial result: [polyhedra with three faces at each corner](conjectures/polyhedra_simple_grid/)**, one case of a question of Ziegler (1995). Every convex polyhedron with n corners and exactly three
  faces at each corner can be redrawn with the same faces and whole-number corners between 0 and n^C, for one constant C. The proof starts from the theorem for triangular faces. For all other polyhedra the question
  stays open. The whole theorem is checked in Lean (statement sha256 `aed5e4adf68f460c`, proof sha256 `6830732ae3166657`, 33 files).
- **New result: [the Oberwolfach problem for tables of 3 and 4](conjectures/oberwolfach_3_4/)**, a partial result. For any numbers of round tables of 3 and 4
  there is a plan in which every two people sit next to each other exactly once, except for 3, 3 and 3, 3, 3, 3. Every n up to 100, all large n without a
  bound and several families were known. Checked in Lean from start to finish (statement sha256 `f1dc145123204472`, proof sha256 `3a3f3e4faeb177de`, 47 files).
- **New result: [the smallest normality measure of a binary sequence](conjectures/normality_measure_minimum/)**, the gap left open by Alon, Kohayakawa, Mauduit,
  Moreira and Rödl (2006). The smallest normality measure of a sequence of N zeros and ones has order log N: the lower bound is theirs, and the upper bound
  C·log N is new; Aistleitner (2013) had c·(log N)². Checked in Lean from start to finish (statement sha256 `56d93c3d412691da`, proof sha256 `d14058a1aa302ee0`, 5 files).
- **New result: [splitting complete graphs into cubes](conjectures/kotzig_cubes/)**, a problem of Kotzig (1979). The edges of the complete graph on n ≥ 2 vertices can be split into d-dimensional cubes exactly when the three
  necessary counting conditions hold, for every d and n. Open were odd d > 5 with n even; D. Huang had settled many of these d four weeks earlier and is credited on the page. The whole theorem is checked in Lean from start to
  finish (statement sha256 `a5d01572cafd407a`, proof sha256 `1302b66ae2cfcf7a`, 10 files).
- **New result: [angles in straight-line drawings of graphs](conjectures/angular_resolution/)**, a question that goes back to Formann, Hagerup, Haralambides, Kaufmann, Leighton,
  Symvonis, Welzl and Woeginger (1990) and is open problem 6 on graph drawing in the Handbook of Discrete and Computational Geometry (2017). Every graph of maximum degree d can be drawn with
  straight edges and all angles at least a constant times log d / d². The bound known before was a constant times 1/d², and some graphs allow no more than log d / d² (both 1990), so the gap is closed.
  The new bound is checked in Lean from start to finish (statement sha256 `1286fdec104c7655`, proof sha256 `1f820af5d957a5df`, 16 files).
- **New result: [the crossing number of the product of two cycles](conjectures/torus_grid_crossing/)**, the conjecture
  of Harary, Kainen and Schwenk of 1973, in full. For all 3 ≤ m ≤ n the graph C_m □ C_n can be drawn in the plane with (m−2)n crossings,
  and with no fewer. It was known for m ≤ 7, and for n ≥ m(m+1). Checked in Lean from start to finish, the drawing and the lower
  bound (statement sha256 `ab0fafe4b4599c2f`, proof sha256 `280709eebf2b4c65`, 13 files).
- **Every result page now says how to cite it**: author, title, the day it was first published here, and the DOI if it has one. On the
  pages of known results the line asks to cite the earlier work first. No statement, proof, kind or rank changed.
- **New result: [the shuffle-exchange conjecture is false](conjectures/shuffle_exchange/).** 2n − 1 rounds of a perfect shuffle and a column of switches do not
  reach every order of 2ⁿ packets for any n ≥ 5, and the same holds for k-way switches with k ≥ 3 and n ≥ 3 (the case n = 3 is Chojecki's, July 2026).
  With what others proved true, every case of the conjecture is decided. The whole proof is checked in Lean.
- **Triangulated polyhedra: a later paper added to [the page](conjectures/steinitz_polynomial_grid/#what-came-after).** I. Pak
  (hexagon:2612.06450, 23 December 2026) builds on this proof and lowers the bound from n^{2281} to O(n^{13.495}); he also gives examples
  that need n^{3/2}. His paper credits this proof for the tripods and their masses. The statement, the proof and the Lean files did not change.

## 2026-12-23

- **Every tree in linear area is archived on Zenodo too** ([10.5281/zenodo.25572189](https://doi.org/10.5281/zenodo.25572189)), with the
  folder as it stood at commit `4c5eb51` and what is needed to re-run the checker. Nothing about the result changed.
- **Two more Zenodo descriptions brought up to date**, with their files unchanged: Kourovka 20.52
  ([10.5281/zenodo.24858377](https://doi.org/10.5281/zenodo.24858377)) now says that others have since settled the full question, and tilted
  R-polynomials ([10.5281/zenodo.24858461](https://doi.org/10.5281/zenodo.24858461)) that both conjectures are now checked in Lean in full.
- **What Marcos has studied.** [How this was made](docs/about.md) and the front page now also list the proofs on drawing trees in
  linear area, on the Oberwolfach problem for any number of large tables and on Dudeney's round table problem.
- **All pages read through for text that was out of date or did not agree.** About twenty passages were corrected, and one line on
  every page of a partial or known result. Among them:
  the odd sizes of K_{m,n} that were open in 1964 no longer include K_{13,17}, which was settled then; the note on running the checker gives
  realistic times; the page on longer odd cycles no longer says that its Theorem 1 is missing from the Lean files (it is
  in them); and the pages of partial and known results say that their data feed the catalogue, not the front page. No statement,
  proof, kind or rank changed.
- **Every tree in linear area: marked † on the front page and ⚠ in the catalogue.** One paper of 2025 on drawing general trees could be read
  only in abstract, as the page already said. The abstract names no bound on the area.
- **The Zenodo description of the cycle formula** ([10.5281/zenodo.24858441](https://doi.org/10.5281/zenodo.24858441)) now says
  that an earlier, independent proof exists. Its files are unchanged.
- **Two more results archived on Zenodo**, each as its own record with a DOI: triangulated polyhedra on a polynomial grid
  ([10.5281/zenodo.25568161](https://doi.org/10.5281/zenodo.25568161)) and on-line chain partitioning
  ([10.5281/zenodo.25568236](https://doi.org/10.5281/zenodo.25568236)). Each record holds that result's folder as it
  stood at commit `6d951d8`, with what is needed to re-run the checker. The two pages now link to their records. Nothing
  about the results changed.
- **A shorter front page.** It now names the full resolutions, links to their pages, and says how to check one. What was
  there before has moved, with nothing removed: the tables that say what is proved, who asked and who found the proof are in the
  [catalogue](CONTENTS.md), with the partial and the known results and the note on what is certain; who did what, how each result
  is checked, and the credits are in [How this was made](docs/about.md). No result, kind, outcome or rank changed.
- **Credits brought up to date.** [How this was made](docs/about.md) now names Claude Opus 5.6, which found the proofs of
  22 December 2026, and lists the proofs Marcos has worked through since the last update.

## 2026-12-22

- **New result: [triangulated polyhedra fit on a polynomial grid](conjectures/steinitz_polynomial_grid/)**, a
  conjecture of Pak and Wilson (2017) and the case of triangular faces of Ziegler's Problem 4.16. There is a constant C
  such that every convex polyhedron with n corners and only triangular faces can be redrawn, with the same faces, with
  whole-number corners between 0 and n^C. The best bound before was n^{O(log n)}, by I. Pak (hexagon:2612.05654, 21 December
  2026), and the proof builds on that paper. For polyhedra with larger faces the question stays open. Checked in Lean from
  start to finish (statement sha256 `4c34addc303f569f`, proof sha256 `4691fe357499debc`, 22 files).
- **New partial result: [the Oberwolfach problem for any number of tables](conjectures/oberwolfach_full/)**. A seating plan
  in which every two people sit next to each other exactly once (for an even number of people: everyone but one fixed
  partner) exists whenever the tables have 44 seats on average, and whenever every table has at least 23. The proof and its Lean
  formalisation were produced by OpenAI's GPT-6.3 Astra, then checked and reviewed with Claude. Checked in Lean from start
  to finish (statement sha256 `6c829ae4a563f0f4`, proof sha256 `154d4d8c916ebccd`, 95 files). "New": partly anticipated. The
  problem stays open for lists with many small tables.
- **New result: [symmetric chains in L(m,n) for every m and all large n](conjectures/stanley_lmn_scd/)**,
  part of a question of R. P. Stanley of 1980. For every fixed m ≥ 5 and all sufficiently large n, the
  partitions that fit in an m × n box can be split into symmetric chains; before, this was known for
  m ≤ 6. There is no bound for how large n must be, so the question for all m and n stays open. Checked
  in Lean from start to finish (statement sha256 `5d995a0a2346e208`, proof sha256 `fb5af90d66c25241`, 58 files).
- **New result: [Dudeney's round table problem](conjectures/dudeney_round_table/)** (1905), for every number
  of people. For every n ≥ 3, n people can be seated at a round table on (n − 1)(n − 2)/2 days so that every
  person sits between every two others exactly once. For even n this is a theorem of Kobayashi,
  Kiyasu-Zen'iti and Nakamura (1993); for odd n only special numbers were known. Checked in Lean from start
  to finish (statement sha256 `b3501184a7141b04`, proof sha256 `afd80c96c812a036`, 43 files).
- **New result: [every tree can be drawn in linear area](conjectures/tree_drawing_area/)**, the answer (yes)
  to a question that Di Battista and Frati (2014) and Chan (2018) call open. There is a constant C such
  that every tree with n vertices can be drawn on an integer grid of area at most C·n, with straight edges
  and no crossings; the best bound before was n·2^{O(√(log log n · log log log n))}. Checked in Lean from
  start to finish (statement sha256 `03b1dec66d99f330`, proof sha256 `d3c22bd12bb729ae`, 20 files).
  One paper of 2025 on drawing general trees could not be read in full; the page names it.
- **Added: [the Oberwolfach problem with four tables](conjectures/oberwolfach_many/)**, a full
  resolution of the four-table case. For every four table sizes of at least 3 there is a
  seating plan in which every two people sit next to each other exactly once (for an even
  number of people: everyone but one fixed partner), except for the sizes 3, 3, 3, 3, where
  there is none. **The whole theorem is checked in Lean, both directions, with no
  hypotheses.** The proof and its Lean formalisation were produced by OpenAI's GPT-6.3 Astra,
  then checked and reviewed with Claude. "New": partly anticipated (every n up to 100, every
  sufficiently large n and several families were known). Five or more tables stay open. The
  checker needs about seven hours for this one proof, more than GitHub allows, so it was run by
  hand; on GitHub the proof is only compiled, and the second checker is not run on it.
- **New result: [path-balanced search trees cost O(log n) per look-up](conjectures/path_balanced_bst/)**. If after
  every look-up in a binary search tree the search path is rebuilt into a complete balanced tree
  (Sleator's path-balance heuristic), then m look-ups in any starting tree with n keys cost
  O((m + n) log n) in total. The best bound before was larger by a factor 2^(log\* n)·(log\* n)². Checked
  in Lean from start to finish (statement sha256 `ae72f36ca674b330`, proof sha256 `b188a34ee805c3b1`, 8 files).
- **New result: [on-line chain partitioning is polynomial](conjectures/online_chains/)**, the
  answer (yes) to a question of H. A. Kierstead of 1981. For every w one on-line algorithm
  partitions every finite order of width at most w into at most 17340·w²⁴ chains; the best bound
  before was w^{O(log log w)}. Checked in Lean from start to finish (statement sha256
  `e72fc96325b4fbc5`, proof sha256 `377facd220c4036e`, 17 files).
- **Queue-number against treewidth now has one row on the front page, not four.** The row of
  [the full answer](conjectures/queue_quadratic/) links to the three pages with other bounds:
  [the cube root](conjectures/queue_delay/), [k²/log k](conjectures/queue_power/) and
  [the first bound](conjectures/queue_treewidth/), which is proved on paper with three steps in
  Lean. All four pages stay as they were, and so do their statements, proofs and grades.
- **[White's conjecture on the genus of complete tripartite graphs](conjectures/white_genus/):
  now checked in Lean in full, and reclassified as a known result.**
  - *In Lean.* `Claim` is now the whole conjecture, for all l ≥ m ≥ n ≥ 1 and with no
    exceptions (statement sha256 `5cb850ac51595db2`, proof sha256 `ec910e0e7c493ec9`, 83 files).
    Before, the drawings for even n and one family with n = 1 were proved on paper only. The new
    part was written with Claude, and its statement was checked by a session that wrote none of
    it. For odd m and even n it uses other constructions than the written proof.
  - *Not the first.* M. N. Ellingham, D. C. Stephens and X. Zha announced a proof of the whole
    conjecture in 2017 and 2018 (mentioned by V. Kurauskas and U. Šiurienė, arXiv:1801.03860).
    No published proof was found. The page said that a proof of the whole was found nowhere and
    that some classes had never been announced; both were wrong. The grade changes from "partly
    anticipated" to "no", and the credit now stands at the top of the page.

- **The front page and nine result pages rewritten for a reader who comes here first.** No
  Lean file, statement, proof or grade changed.
  - Each row of the front page now says what is proved in one or two sentences, who asked,
    and which model found the proof. The longer accounts that stood there are on the
    results' own pages. The nine pages (thickness, Heffter arrays, three tables,
    queue-number and stack-number, tight cycles, 5-cycles, 7-cycles, longer odd cycles,
    Tree Product) now open with the theorem.
  - Corrected: the summary tables of [the cycle formula](conjectures/cycle_consistency_probability/)
    and of [Ku's Conjecture 5.4](conjectures/ku_kinarow_conj54/) still said "Full
    resolution" though both are known results; a link on the page of
    [flag layered families](conjectures/flag_layered_blowup/) led nowhere; the front page
    said that every result had been searched again on 2 and 5 December, which was not true
    of those added later, and that nearly all come from papers of 2025 and 2026, which is
    no longer so.
  - The automatic check of the front page now also compares each page with its data,
    checks the fingerprints a page quotes and every link inside the repository, and
    refuses rows that are too long. It would have caught the first two mistakes.
- **Every result listed as new was searched for again**, with a program that asks the
  literature, GitHub, Zenodo and the registries of machine-found results the same questions
  for each. Two pages changed because of it:
  - **Reclassified: [a quasigroup of order 18](conjectures/cgmn_recursive_mds_q18/) is a
    known result.** Alejandro Lizardi published tables of orders 14 and 18, with a program
    that checks them, on 19 June 2026 (`alejlizardi/Periapsis_papers`, commit cd417e4), and
    two more constructions were public before the page here. The searches of 4 and
    5 December missed all three. The page here called the case "the last open case", which
    was wrong. The proof is correct, checked in Lean and independent, but it is not a first.
  - **[Kourovka problem 20.52](conjectures/kourovka_20_52_class_deficiency/) has been
    answered in full by others**, and the answer is no: m = 2¹⁴ is impossible (announced by
    H. Jiao on 28 November 2026, proved in Lean by two people on 15 December). The page
    and the front page now say so. The partial result here, the family of groups for odd
    powers of 2, stands as it was, with the same grade.
- **Corrected: the row and page of [Procesi's embedding problem](conjectures/procesi_embedding_charp/)**
  said that the algebras are over F_p. They are over F_p[θ]/(θ²), as the Lean statement and
  the rest of the page always said. It was the one mismatch found when all 41 Lean
  statements were read next to the front page.
- **A second proof checker.** [`scripts/second_checker.sh`](scripts/second_checker.sh) hands
  a proof to nanoda, a checker written by other people that shares no code with Lean's own.
  It now runs on GitHub whenever a proof changes. What it gave for the proofs here is in
  [docs/verification.md](docs/verification.md#a-second-checker-not-leans-own).
- **Added: [queue-number against treewidth, at least 2 to the power of a cube root](conjectures/queue_delay/)**,
  a partial result on what is left of Open Problem 4 of Dujmović, Morin and Wood (2005):
  how fast the largest queue-number of a graph of treewidth k grows. Proved: for every
  D ≥ 1 there is a finite bipartite graph of treewidth at most 32·D³ that needs at least
  2^(D−2) queues; [the page of 19 December](conjectures/queue_quadratic/) had 256·D⁵. The
  upper bound is 2^k − 1 (Wiechert, 2017), and whether the growth is of the form c^k stays
  open. **The whole statement is checked in Lean, with no hypotheses.** The proof and its
  Lean formalisation were produced by OpenAI's GPT-6.3 Astra, then reviewed with Claude;
  the proof in words was written with Claude from the Lean files. "New": fairly sure. The
  three earlier pages on the same quantity now point to it.
- **Reclassified: [graphs with no octahedron and n²/36 edges](conjectures/erdos_579_density/)
  is a known result.** Tanmay Patil published a Lean proof for every density below 1/16, made
  with OpenAI Codex, on 20 December 2026 at 16:38 UTC
  (`TanmayPatil-1/math-research-records`, commit b9f583c). That contains the bound n²/36, which
  was added here three hours later as a partial result graded "fairly sure". The search made
  before the release did not find that record; it was found on 22 December. The proof here is
  correct, checked in Lean and independent, but it is not a first. The page, the table and
  the counts now say so; no Lean file changed. It moved from rank 25 to the end of the
  known results (ranks of the results below it shifted by one).
- **Wording: the paragraph "Reasons for doubt" is gone from twelve result pages.** It was about
  unpublished work by others and could be read as doubt about the proofs. What was not searched
  is still listed on each page, and so is earlier work by others. No statement, proof or grade
  changed.

## 2026-12-20

- **Added: [graphs with no octahedron, n²/36 edges and only small independent sets](conjectures/erdos_579_density/)**,
  a partial result on Erdős problem 579, and a follow-up to someone else's answer. The
  problem asks whether a graph on n vertices with no octahedron K_{2,2,2} and at least δn²
  edges must have an independent set of linear size, for every δ > 0. The answer is no,
  and that answer is not from here: it was first proved, with a Lean proof and
  δ = 3/2048, by a solver named "Jordan" on conjectures.io (accepted there on 3 October
  2026, and since rebuilt by three other groups). Proved here, by a different
  construction: for every ε > 0 there are arbitrarily large graphs with no octahedron, at
  least n²/36 edges and no independent set of more than εn vertices. So the largest such
  density is at least 1/36 instead of 3/2048, about 19 times more; it is at most 1/8
  (Erdős, Hajnal, Sós and Szemerédi, 1983), and its exact value stays open. **The whole
  statement is checked in Lean** (statement sha256 `b37334257aa5865b`, proof sha256
  `49b1c14786e07f38`, 9 files). The construction and its Lean proof were produced by
  OpenAI's GPT-6.3 Astra, then reviewed with Claude: the bound was stated as a claim of
  its own and proved from the author's lemma, the Lean statement was compared with the
  sentence above and with Mathlib's definitions and tested in Lean, and the checker was
  run again. Graded "fairly sure" for the number 1/36: nothing above 3/2048 was found in
  the searches of 20 December 2026; the negative answer itself is graded as someone
  else's. Ranked 25th, next to the other follow-up to someone else's disproof (ranks of
  the results below it shifted by one). The front page now names thirteen results with
  proofs by OpenAI's GPT-6.3 Astra, and [docs/prior-art.md](docs/prior-art.md) says
  fifteen of forty results.

## 2026-12-19

- **Corrected: counts and credits on the front page**, which had not followed the three
  results on queue-number and treewidth added the same day. Two results, not one, are
  proved on paper with a part checked in Lean
  ([White's conjecture](conjectures/white_genus/) and
  [the first bound on queue-number against treewidth](conjectures/queue_treewidth/));
  twelve results, not nine, have proofs by OpenAI's GPT-6.3 Astra, and the three new ones
  are now named there; and [docs/prior-art.md](docs/prior-art.md) says fifteen of
  thirty-nine results, not of thirty-six. The answer to the treewidth question was added
  to the highlights. No result, statement or grade changed.
- **Added: [queue-number is not bounded by a polynomial in treewidth](conjectures/queue_quadratic/)**,
  a full answer to Open Problem 4 of Dujmović, Morin and Wood (2005): is the queue-number
  of a graph bounded by a polynomial in its treewidth? The answer is no. For every D ≥ 1
  there is a finite bipartite graph of treewidth at most 256·D⁵ with queue-number at least
  2^(D−2), so for every C and d there are graphs of treewidth k that need more than C·k^d
  queues, for every large enough k. The published bounds were k + 1 and 2^k − 1 (Wiechert,
  2017); how fast the queue-number really grows between the new bound and 2^k − 1 stays
  open. The bound is weak for small k: it exceeds k + 1 for no k below about 1.5·10¹⁰.
  **The whole statement is checked in Lean** (statement sha256 `c806db24ca4d1161`, proof
  sha256 `e59570611b86d679`, 8 files). The proof and its Lean formalisation were produced
  by OpenAI's GPT-6.3 Astra, then reviewed with Claude: the Lean statement was compared
  with the problem and with the textbook definitions and tested in Lean from several
  sides, the checker was run again, and the written proof was read once. Graded "fairly
  sure": nothing that grows faster than k was found in the searches of 19 December 2026;
  the author's notes credit notes of the public repository
  `123dd114514/queue-number-treewidth` as related to the starting point. Ranked 2nd
  (ranks of the results below it shifted by one). It was added together with the two
  entries below, which are partial results on the same problem by earlier proofs; each of
  the three bounds is the largest in some range of k.
- **Added: [queue-number against treewidth, about k²/log k queues](conjectures/queue_power/)**,
  a second partial result on Open Problem 4 of Dujmović, Morin and Wood (2005), added
  together with the entry below. For every k ≥ 56 there is a finite bipartite graph of
  treewidth at most k with queue-number at least k²/(120⌈log₂ k⌉), and for every k ≥ 2³²
  one with queue-number at least k^(3/2). It is the first lower bound that grows faster
  than a multiple of k; the published one is k + 1 (Wiechert, 2017). This bound does not
  answer the problem (the entry above does). The bound exceeds k + 1 only from k = 1321 on,
  and the bound of the entry below is at least as large up to k = 1402. **The whole
  statement is checked in Lean** (statement sha256 `f1789add46f2cba8`, proof sha256
  `63918156375ad09e`, 6 files). The proof and its Lean formalisation were produced by
  OpenAI's GPT-6.3 Astra, then reviewed with Claude: the Lean statement was compared with
  the problem and with the textbook definitions, the checker was run again, and the
  written proof was read once. Graded "fairly sure": nothing that grows faster than k was
  found in the searches of 19 December 2026; the proof credits notes of the public
  repository `123dd114514/queue-number-treewidth` as related to its starting point.
  Ranked 7th, first of the partial results (ranks of the results below it shifted by
  one).
- **Added: [queue-number against treewidth](conjectures/queue_treewidth/)**, a partial
  result on Open Problem 4 of Dujmović, Morin and Wood (2005): is the queue-number of a
  graph bounded by a polynomial in its treewidth? For every k ≥ 2 there is a finite graph
  of treewidth at most k with queue-number at least k + ⌈(k + 1)/16⌉, about 17k/16. The
  published lower bound is k + 1 (Wiechert, 2017) and the upper bound 2^k − 1; the new
  bound is still linear, so it does not answer the problem (the first entry of this day
  does). **Proved on paper; three steps of the
  argument are checked in Lean** (the score step of the game, the matching behind
  inequality (3), and the arithmetic that gives n ≤ 16d; statement sha256
  `2399baf3bde84683`, proof sha256 `965db0b304b47588`, 5 files). The theorem on graphs is
  written in Lean but not proved there, so the result is listed in the table "Partly
  machine-checked", and not among the results checked in Lean. The proof was found by
  OpenAI's GPT-6.3 Astra, then reviewed with Claude: two reviews of the written proof, on
  18 and 19 December 2026, the second without sight of the first; neither found a hole.
  Graded "partly anticipated": for k ≤ 15 the bound is Wiechert's, and a public,
  unrefereed, AI-assisted repository of 27 November 2026
  (`123dd114514/queue-number-treewidth`) claims k + 2 for every k ≥ 3, which is better up
  to k = 15 and equal up to k = 31; the bound here is larger from k = 32 on. The
  description of layers at the start of the proof comes from notes of that repository,
  which also has small cases of four later steps; both are credited. The search for
  earlier work was made on 18 December and repeated on 19 December 2026. Ranked 19th
  (ranks of the results below it shifted by one).
- **Partly checked in Lean: [White's conjecture on the genus of complete tripartite
  graphs](conjectures/white_genus/)** (a full resolution, proved on paper). Added on
  12 December 2026 as a result proved on paper only. A large part of it is now also checked
  in Lean, with no hypotheses (statement sha256 `8de1aaec7c55b92f`, proof sha256
  `f25362f79841091f`, 55 files): the lower bound, for every l ≥ m ≥ n ≥ 1, and the upper
  bound whenever the smallest part n is odd, except for n = 1 with m even, m ≥ 4 and
  l ≡ 2 (mod 4). Lean has no surfaces, so the Lean statement describes each drawing by a
  rotation system (the order of the edges around every vertex) and reads the genus off
  Euler's formula; that this gives the genus is a classical theorem, not checked in Lean.
  Some cases are done in Lean by other constructions than the written proof's (n = 1, and
  parts of its sections 7 and 8), and the Lean files prove the part of Ringel's formula they
  use instead of citing it. Every case with n even, and that family, is still proved on
  paper only. The Lean proof was written with Claude in two stages (18 and 19 December);
  after each, a Claude session that wrote none of it compared `Statement.lean` with the
  conjecture, using test files of its own, and ran the checker again. Label `written` →
  `lean-partial`: the row moves from the table of results proved on paper only to the
  table "Partly machine-checked", and that table's wording now says "part of" each proof
  instead of "the core of" it. Kind (full resolution), place and grade ("partly
  anticipated") unchanged; a short search for new work on 18 December 2026 found nothing.
  No result here is proved on paper only any more, so that table is gone from the front
  page.

## 2026-12-18

- **Now checked in Lean: [odd cycles of length 9 and more in complete tripartite
  graphs](conjectures/tripartite_odd/)** (a partial result on the question in Billington's
  survey of 2004). Added on 12 December 2026 as a result proved on paper only. Every
  theorem of it is now checked in Lean, with no hypotheses (statement sha256
  `fabb3d2a5570c14b`, proof sha256 `05e85c859673c37c`, 41 files): the main theorem for
  large parts, in both directions; the theorem for parts with a common divisor; the
  necessary conditions for all sizes, including the extra condition for small parts; and
  the two families on the boundary. All finite data of the proof (the tables of walks, the
  basis of 31 walks and the inverse of its matrix, the link forests, the 73 profile
  tables) are checked by Lean's kernel. Only the computer search for small triples is
  outside Lean. The Lean proof was written with Claude, in two stages the same day; after
  each, a Claude session that wrote none of it compared `Statement.lean` with the written
  proof and ran the checker again. Label `written` → `lean`; the row moves from the table
  of results proved on paper to the table of partial results. Kind (partial), place and
  grade ("fairly sure") unchanged: the search for earlier work was repeated on
  18 December 2026 and found nothing new. The front page now says one result is proved
  on paper only.

- **Now wholly checked in Lean: [tight Hamilton cycles for triples, every admissible
  number of points up to 64, and two steps to larger
  ones](conjectures/tight_triples_lift/)** (a partial result on the Bailey–Stevens
  conjecture for triples). Added on 12 December 2026 with the orders from 5 to 64 checked
  in Lean and the two steps (from m points to 2m, and for odd t from t to 7t) proved on
  paper only. The two steps and the family of orders they give are now checked in Lean
  too (statement sha256 `3d2f28f1bfb6137e`, proof sha256 `9992b8418193c0b8`, 24 files).
  The Lean proof follows the written proof, with the same constructions and the same table
  of patterns; it was written with Claude, and a Claude session that wrote none of it
  compared the new `Statement.lean` with the written statements and ran the checker again.
  The statement now says more: `Claim` is the two steps and their consequence, which
  contains the orders up to 64 checked before. Label `lean; the two steps … are proved on
  paper` → `lean`. Kind (partial), place and grade ("fairly sure") unchanged: the search
  for earlier work was repeated on 18 December 2026 and found nothing new. The conjecture
  stays open, first at 65.

- **Now checked in Lean: [integer Heffter array sets of widths three and
  five](conjectures/heffter_arrays/)** (Morini and Pellegrini's Problems 1 and 2). Added on
  12 December 2026 as a result proved on paper only; the whole theorem is now checked in
  Lean, with no hypotheses (statement sha256 `4eef5c1194b1e8b1`, proof sha256
  `6d4705d0c97d0236`, 13 files). The Lean proof follows the written proof: the sixteen base
  records and seven patterns are Lean tables whose certificates the kernel checks, and the
  rest (the label count, the cutting of the lines, the choice of base, stacking) is proved
  in general. It was written with Claude; a Claude session that wrote none of it compared
  `Statement.lean` with the definition and the two problems in the source and ran the
  checker again. Label `written` → `lean`; the row moves from the table of results proved on
  paper to the full resolutions, sixth there, after the Tree Product result (ranks of the
  results below it shifted by one). The remark on Archdeacon's conjecture is unchanged and
  still not claimed; it is not in Lean. Grade unchanged ("partly anticipated"): the search
  for earlier work was repeated on 18 December 2026 and found nothing earlier than the
  manuscript already credited. The front page now says two results are proved on paper only.

## 2026-12-13

- **Added: [the Oberwolfach problem with three tables](conjectures/oberwolfach_three/)**,
  a full resolution of the three-table case, checked in Lean. For all integers
  3 ≤ a ≤ b ≤ c and n = a + b + c, the complete graph K_n (n odd), or K_n minus a perfect
  matching (n even), splits into copies of the union of three cycles of lengths a, b and
  c, except for (3, 3, 5), where it does not. The Oberwolfach problem goes back to
  G. Ringel (1967); two tables were settled by T. Traetta in 2013, who wrote in 2024 that
  "no complete solution is known as soon as F has 3 or more cycles". The checker accepts
  the whole statement, both directions, with no hypotheses (statement sha256
  `d00cca6c075afc6d`, proof sha256 `f4f4eb35595c5b9c`, 54 files). The proof rotates one
  starting night built from two strips that can be lengthened, with listed plans for
  n ≤ 100 and 16,483 certified base cases for 101 ≤ n ≤ 132; the exception is proved
  impossible inside Lean. The proof and its Lean formalisation were produced by OpenAI's
  GPT-6.3 Astra. A Claude session that wrote none of it ran the checker, compared the Lean
  statement with the source using test files of its own, ran the programs again, and
  searched for earlier work; the description of the construction in words was not
  reviewed line by line. Grade "partly anticipated": every n up to 100 (by computer),
  every sufficiently large n (by existence proofs with no bound) and several infinite
  families were known, and a pull request of 1 December 2026 in another public repository
  gives the cases n = 101 and n = 103; a solution for all sizes was found nowhere. The
  problem for four or more tables is not settled here. Listed third among the full
  resolutions; a highlight was added, and the counts on the front page and in
  docs/prior-art.md were updated.
- **Reclassified as known: [the cycle formula](conjectures/cycle_consistency_probability/).**
  Its page said "fairly sure" that the result was new. It was not first: it became known
  here in December 2026 that the corrected formula had been proved earlier, in October
  2026, and that the formula printed in the paper was a misprint. The proof here was
  accepted on 26 November 2026, about a month later, and was found independently; it stays
  as a later, Lean-checked proof. No public note of the earlier proof was found on
  13 December 2026 (arXiv, other preprint archives, citation indexes, GitHub and the web
  were searched), so it is not cited yet; it will be once it is public. The result moves
  from the full resolutions to the known results: ten full resolutions and fifteen known
  results now. No Lean file changed. The count in docs/prior-art.md is corrected to
  fifteen. The archived copy on Zenodo (version 1 of 5 December 2026) and the Palomar
  registry entry were made before this correction and still describe the result as new.

## 2026-12-12

- **Now fully machine-checked: [the thickness of complete bipartite graphs](conjectures/bipartite_thickness/).**
  Added earlier today as a proof on paper with a Lean version in progress. The Lean version
  is finished: the checker accepts the whole statement with no hypotheses (statement sha256
  `890875a453664127`, proof sha256 `acfcc1d91398b6c9`, 31 files), namely that
  ⌈mn/(2(m + n − 2))⌉ planar layers exist for K_{m,n} and that no smaller number does, for
  layers drawn in the plane with continuous curves. Euler's bound for such drawings, which
  Mathlib does not have, is proved in the Lean files. Label `written` → `lean`; the result
  moves from the table of results proved on paper to the full resolutions, still second.
  The proof and its Lean formalisation were produced by OpenAI's GPT-6.3 Astra; a session
  that wrote none of the Lean files ran the checker and compared the Lean statement with
  the printed conjecture. The grade stays "partly anticipated". On the same occasion three
  counts on the front page and one in docs/prior-art.md were corrected ("seven highlights",
  "Eight results are different", "thirty-five results").
- **Added: [the thickness of complete bipartite graphs](conjectures/bipartite_thickness/)**,
  proved on paper and not machine-checked; a Lean version is in progress. For all positive
  m, n with m + n ≥ 3, the thickness of K_{m,n} is ⌈mn/(2(m + n − 2))⌉: the formula of
  Beineke, Harary and Moon (1964), who proved it for all sizes but a family with m and n
  both odd; that it holds there too is Conjecture 5.1 of Mäkinen and Poranen's
  bibliography and "the long-standing conjecture" of Hu and Chen (2024). The proof is one
  construction for every size (two hubs a layer, runs of consecutive columns for the other
  rows, one changed layer for the odd sizes). It was found by OpenAI's GPT-6.3 Astra, then
  reviewed with Claude: read line by line by a session that did not write it, rebuilt from
  the text by a separate program (every size left open in 1964 with m ≤ 200 among the
  sizes tried), its arithmetic steps tested for every case up to k = 400. Graded "partly
  anticipated": most sizes are of 1964, the open sizes with n = m + 4 and n = m + 8 are Hu
  and Chen's (2018, 2024), and Poranen and Mäkinen reported computer-found layers for the
  open sizes with m < 30 (2005); a proof for every size was found nowhere (searched
  12 December 2026). Listed second on the front page; the ranks below it move down by one.
- **Now fully machine-checked: [queue-number is not bounded by stack-number](conjectures/queue_by_stack/).**
  The three classical theorems about the Hilbert transform of step functions that the
  Lean statement took as hypotheses (it preserves the L² norm; it is bounded on L⁴; a
  form of Calderón's first commutator estimate) are now proved in Lean, for step
  functions, through an explicit analytic function in the upper half-plane, in twenty
  new files. `Claim` is now `NoBound` alone, with no hypotheses. The definitions of
  layouts and of `NoBound` did not change, and the three statements moved unchanged to
  `Classical.lean`; a session that wrote none of the Lean files checked the new
  `Statement.lean`. The checker accepts the 92 files with the three standard axioms
  (statement sha256 `8ce869846db007f9`, proof sha256 `9a67a3e9d3637769`). The label
  changes from partly machine-checked to `lean`: the result moves from the table "Partly
  machine-checked", now empty and no longer shown, to the full resolutions, where it is
  still first. The page, the header of the written proof and the front page say so. A
  short search for earlier work the same day found nothing new.
- **Added: [odd cycles of length 9 and more in complete tripartite graphs, the exact
  conditions when the parts are large](conjectures/tripartite_odd/)**, a partial result on
  the question in Billington's survey of 2004, proved on paper and not machine-checked.
  For every odd length L = 2k + 1 from 9 on and r ≤ s ≤ t with r ≥ 2·10⁹·k⁸, the graph
  K_{r,s,t} splits into L-cycles if and only if r, s, t have the same parity, L divides
  rs + rt + st and t(r + s) ≤ 2k·rs, the boundary case included. A second theorem gives
  the same for parts of any size with a suitable common divisor (at length 9: all multiples
  of 4), and the page records one more necessary condition for small parts. No single
  length is settled completely, unlike lengths 5 and 7 on their own pages: the bound is
  far beyond any computation, and most small sizes stay open. The proof was found by
  OpenAI's GPT-6.3 Astra, then reviewed with Claude: a separate session read it line by
  line, reran the author's programs and wrote its own checking program from the text. Its
  limits: a written proof of about 550 lines, nothing machine-checked, no mathematician has
  read it. Graded "fairly sure" as new: theorems of 2026 on dense graphs cover large
  nearly balanced sizes only and give no bound. It is the third result in the table
  "Proved on paper, not machine-checked"; in the order of results it sits after the two
  problems on Heffter array sets, and every result below it moved down one place.
- **Added: [tight Hamilton cycles for triples, every admissible number of points up to
  64, and two steps to larger ones](conjectures/tight_triples_lift/)**, a partial result
  on the Bailey–Stevens conjecture of 2010 for triples. Checked in Lean: for every n from
  5 to 64 not divisible by 3, the sets of three points among n can be divided among tight
  Hamilton cycles (in print this was known up to 46, with 43 missing). Proved on paper,
  not machine-checked: existence passes from m ≥ 5 points to 2m, and from an odd number
  t ≥ 5 of points to 7t. The conjecture stays open, first at 65 points. The page says
  that a theorem for all large orders was announced by others in November 2026 without
  a bound or a paper, and that doubling extends a theorem of 2024. Its list of earlier
  work includes two papers of 2025 that were checked against the eleven new orders before
  release and cover none of them: one decomposes into shorter tight cycles, the other
  uses the weaker Berge kind of cycle. The proof and the
  Lean files were produced by OpenAI's GPT-6.3 Astra; it was then reviewed with Claude,
  and the Lean checker was re-run independently. In the order of results it sits after
  the two problems on Heffter array sets, and every result below it moved down one place.
- **Widened: [White's conjecture on the genus of complete tripartite graphs](conjectures/white_genus/)
  is now proved for all sizes, on paper, not machine-checked.** The page added earlier
  today (next entry) covered two odd smaller parts. It now carries a proof that for all
  l ≥ m ≥ n ≥ 1 the orientable genus of K_{l,m,n} is ⌈(l − 2)(m + n − 2)/4⌉: White's
  conjecture of 1969 as printed. The result changes from a partial result to a full
  resolution and stays in the table "Proved on paper, not machine-checked". The proof was
  found by OpenAI's GPT-6.3 Astra, then reviewed with Claude. `PROOF.md` is now Astra's
  text with the corrections of the review, which are listed at its end; Astra's generator
  of the embeddings and two independent checkers are on the page; the earlier write-up of
  the case of two odd parts, with its programs, is kept unchanged in `both_odd/`. How it
  was checked: a separate session read all of it line by line, the constructions were
  rebuilt from the text six times by separate programs, and two programs that share no
  code made more than 17,000 checks of embeddings printed by the generator. Its limits: the
  proof is about 1,200 lines in many cases, nothing in it is machine-checked, and no
  mathematician has read it. Graded "partly anticipated": every case with m + n even and
  l ≥ m + n (Ellingham and Stephens, 2009), several families and most of the case of a
  part of size one were in print, and Ellingham, Stephens and Zha announced many classes
  in 2003 and 2004 without publishing a proof; a proof of the whole conjecture was found
  nowhere (searched 11 and 12 December 2026). Three papers say the case of three even
  parts was settled in 1990; that citation looks wrong, the page says why, and the case
  is proved here directly. On the front page the result is a sixth highlight, and three
  sentences that spoke of "a case of White's conjecture" now name the conjecture. In the
  order of results it is second, after the result on queue-number and stack-number;
  every result from the Mahmoodian–Mirzakhani conjecture down to the Heffter array sets
  moved down one place.
- **Added: [integer Heffter array sets of widths three and five](conjectures/heffter_arrays/),
  a result proved on paper, not machine-checked.** For c ≥ 1 and odd m with
  mkc ≡ 0, 3 (mod 4), an integer Heffter array set IHS(m, k; c) exists for k = 3, m ≥ 5 and
  for k = 5, m ≥ 7. This answers Problems 1 and 2 of F. Morini and M. A. Pellegrini
  (arXiv:2510.08302, October 2025). Partly anticipated: Y. Zhang and G. Chen had the cases
  of width three with three or four arrays (a manuscript on GitHub, October 2026), and the
  case of one array is classical. Together with published results and one preprint that is
  not refereed, the theorem gives the integer clause of Archdeacon's conjecture of 2015 on
  Heffter arrays; the page does not claim that. The proof was found by OpenAI's GPT-6.3
  Astra, then reviewed with Claude. It is listed in the table of results proved on paper,
  above the case of White's conjecture, and every result below it moved down one place.
- **Added: [complete tripartite graphs split into 7-cycles exactly when four simple
  conditions hold](conjectures/tripartite_c7/)**, a partial result checked in Lean as a
  whole. For positive integers r ≤ s ≤ t, K_{r,s,t} has a decomposition into 7-cycles if
  and only if r + s + t ≥ 7, r, s, t have the same parity, 7 divides rs + rt + st and
  t(r + s) ≤ 6rs. This settles the length-7 case of the question in Billington's survey
  of 2004 (section 2.4), which asks for every odd length greater than 3; lengths 9 and
  more stay open. The proof and its Lean formalisation were produced by OpenAI's GPT-6.3
  Astra, the Lean files building on the Lean proof of the 5-cycle theorem here; it was
  then reviewed with Claude, and the Lean checker was re-run independently. In the order
  of results it sits after the 5-cycle theorem, and every result below it moved down one
  place.
- **Added: [a case of White's conjecture on the genus of complete tripartite graphs](conjectures/white_genus/),
  a partial result proved on paper, not machine-checked.** For all l ≥ m ≥ n ≥ 3 with m
  and n odd, the orientable genus of K_{l,m,n} is ⌈(l − 2)(m + n − 2)/4⌉, the value White
  conjectured in 1969. The proof was found by OpenAI's GPT-6.3 Astra, then reviewed with
  Claude; the written proof, the programs and the page were written afresh for this
  repository. There is no Lean proof, because Mathlib has no graph genus and no
  embeddings of graphs in surfaces: a separate session read the proof line by line, the
  constructions were rebuilt from the text by separate programs, and the programs on the
  page test every pair of odd sizes 3 ≤ n ≤ m ≤ 75 with l up to m + 5. Graded "partly
  anticipated": the cases l ≥ m + n (Ellingham and Stephens, 2009) and m = n were in
  print, a few single cases too, and Ellingham, Stephens and Zha announced most of the
  rest in 2003 and 2004 without publishing a proof; the range m ≤ l < m + n with m > n is
  new in print as far as searched (11 and 12 December 2026). With two published results
  for a part of size one, White's formula now holds whenever the two smaller parts are
  both odd. Nothing is claimed when m or n is even. It is the only result here with no
  machine check at all, and it is listed in a table of its own, "Proved on paper, not
  machine-checked", apart from the table of the partly machine-checked result; the script
  that builds the front page (`scripts/build_index.py`) was changed to keep these two
  tables apart. In the order of results it sits after Procesi's embedding problem, and
  every result below it moved down one place.
- **Added: [queue-number is not bounded by stack-number](conjectures/queue_by_stack/)**, a
  negative answer, checked in Lean except for three classical theorems of analysis. For
  every q there is a finite graph with a layout on three stacks and no layout on q queues.
  The question goes back to Heath, Leighton and Rosenberg (1992) and is Open Problem 2 of
  Dujmović and Wood (2005). Unlike every other result in this repository, the Lean theorem
  has hypotheses: `Claim` says that the answer follows from three statements about the
  Hilbert transform of step functions (it preserves the L² norm; it is bounded on L⁴; a
  form of Calderón's first commutator estimate). Lean's library has no Hilbert transform,
  so these are taken from the literature, and the derivation of the third from the theorem
  as printed is a proof on paper. The result is therefore labelled as partly
  machine-checked and has a table of its own on the front page. The checker accepts the 72
  files with the three standard axioms (statement sha256 `eddceb1547908e7a`, proof sha256
  `5e53a97db4e5e47f`). The proof was found by OpenAI's GPT-6.3 Astra, then reviewed and formalised
  in Lean with Claude; it starts from an unfinished public draft by Pat Morin, credited on
  the page. The page and the written proof were written afresh for this repository.
  Searched for earlier work on 11 and 12 December 2026: nothing found. It is placed first;
  every other result moved down one place.
- **Front page corrected.** Two general sentences were out of date after the addition
  above. "What these results are" still spoke of four highlights; there are five, and it
  now says that nearly all the other results are conjectures from papers of 2025 and
  2026. The summary in `CITATION.cff` described an earlier state (one result proved on
  paper with one part in Lean); it now says that a result which Lean does not check in
  full is listed in a table of its own and marked as such. No claim was added or removed.

## 2026-12-11

- **Added: Procesi's embedding problem, a partial result, checked in Lean.** For every
  prime p and every k ≥ 1, the algebra A/(θ) × A over A = F_p[θ]/(θ²), with the norm
  x^{pk}·b, is a Cayley–Hamilton algebra of degree pk + 1 in the sense of Procesi's
  Definition 2.1 (Serdica Math. J. 51, 2025), and no ring homomorphism from it to
  (pk + 1) × (pk + 1) matrices over a commutative ring that respects the norm is injective.
  The Lean statement also contains J. Luo's trace lemma for 2 × 2 matrices, with a proof by
  hand. The page says plainly that this sharpens the problem and does not settle it in the
  form Procesi intends: every example fails through a scalar that every representation
  kills, and nothing is said in degrees d ≤ p, so nothing in degree 2. Three further
  statements proved on paper only are mentioned in a remark on the page and are not part of
  the result. Graded "partly anticipated" (the matrix lemma is Luo's). It is placed after
  the result on Schwartz's spheres; every result below it moved down one place.
- **Added: [the Mahmoodian–Mirzakhani conjecture](conjectures/tripartite_c5/)**, a full
  resolution checked in Lean: for positive integers r ≤ s ≤ t that are all even or all
  odd, with 5 dividing rs + rt + st and t ≤ 4rs/(r + s), the complete tripartite graph
  K_{r,s,t} splits into 5-cycles. Mahmoodian and Mirzakhani proved in 1995 that these
  conditions are necessary and conjectured that they are sufficient; the case of three
  odd, different sizes had stayed open. The proof was found by OpenAI's GPT-6.3 Astra,
  then reviewed and formalised in Lean with Claude; the page and the written proof were
  written afresh for this repository. The checker accepts the 27 files with the three
  standard axioms (statement sha256 `904638c0a2407940`, proof sha256
  `b58ef634c1bb8c04`). The proof uses 1703 tables found by a computer search, each
  checked inside Lean's kernel. Searched for earlier work twice on 11 December 2026:
  no proof or announcement of one was found. Of the 1995 chapter only the first two
  pages could be read. It is listed first among the full resolutions; every other
  result moved one place down in the order.

## 2026-12-10

- **Author names corrected on two pages.** The page on Schwartz's triangulated spheres
  gave wrong first initials for three of the four authors of arXiv:2611.12065; it now
  reads L. Fernando, E. Dhananjaya, R. Ranasinghe and D. Priyadarshani, as on arXiv. The
  page on the quasigroup of order 18 called the author of arXiv:2604.01105 "V. M. Klimov";
  it now reads P. I. Klimov (Petr Igorevich Klimov), as on arXiv and in the journal
  version. On the front page, the names of the four 1998 authors now link to their 1998
  paper, not to Klimov's. The wrong name was also in a comment of that result's
  `Statement.lean`. Only that comment changed: with comments removed the file is
  identical to before. The result was checked again, and its page shows the new
  fingerprint. No statement or proof changed.

## 2026-12-06

- **Ultra-Euclidean pages: standard terms, and an acknowledgement.** Both pages now use
  the words *support* and *order* of a Laurent polynomial, as suggested by Neil Epstein,
  and the page that answers Elliott and Epstein's Problem 8.6 thanks him for a useful
  conversation about the proof. On the front page, the paragraph about results proved on
  paper is shortened, since no result is in that position now. No statement or proof
  changed.
- **Tilted R-polynomials: the second conjecture is now machine-checked too.** He and
  Yu's Conjecture 4.15 (their tilted R-polynomial equals Gao, Gao and Gao's in type A) is
  proved in Lean from the definitions of the two papers, with no hypothesis, using none of
  their theorems; until now it was a proof on paper resting on Theorem 4.8 of He and Yu's
  preprint. The Lean claim now also says: with He and Yu's affine Weyl group modelled as
  the group of affine permutations of the integers, for every n, every sufficiently
  dominant regular μ (their bound 3ℓ(w_0) + 3), all permutations x, u, v with u ≤_x v and
  every family of polynomials obeying their three rules for R-polynomials, the polynomial
  at w_{μ,x}(u), w_{μ,x}(v) is the path formula of Gao, Gao and Gao's Conjecture 6.23
  and, at q = #K, the number of points of their open tilted Richardson variety over every
  finite field K; and such families exist. The proof applies Dyer's path formula for
  Coxeter groups to the affine symmetric group and matches the increasing chains it
  counts with the paths of the formula. The checker accepts the 74 files with the three
  standard axioms (statement sha256 `6512be1db6891266`, proof sha256 `7bc59508afc5639b`;
  before: `058fa52f2789e1c7` and `77a079709a847543`, 36 files). 21 of the new files are
  copies, with credit, of Lean files from two public projects under the Apache License
  2.0, openai/math (15 files) and TauCeti (6 files); `THIRD_PARTY.md` in the result's
  folder lists them and what was changed. The new part of the statement was compared
  with He and Yu's paper by AI reviewers that did not write the proofs. The result is
  now listed among the machine-checked results (label `lean`, was `lean-partial`); the
  written proof and its reviews stay on its page as history. No new search for earlier
  work was made for this update; the search of the same afternoon (below) found nothing
  new. Kind, rank and grade unchanged.
- **Tilted R-polynomials: the first of the two conjectures is now machine-checked in
  full.** Gao, Gao and Gao's Conjecture 6.23 is proved in Lean from the definitions, with
  no hypothesis. The Lean claim now also says that, over every finite field K, for all
  permutations u, v and every sequence **a** with u ≤_**a** v, the set of complete flags of
  K^n cut out by the rank conditions of their Definition 4.1 does not depend on **a**, and
  its number of points is the path formula, for every reflection ordering. Until now the
  step from the varieties to the four rules of their Proposition 6.19 was cited from their
  preprint; ten new Lean files prove it, by a linear-algebra argument that is not theirs.
  The checker accepts the 36 files with the three standard axioms (statement sha256
  `058fa52f2789e1c7`, proof sha256 `77a079709a847543`; before: `0ae9dd963f7990a8` and
  `d3b5f70bba87c555`, 26 files). The new part of the statement was compared with their
  Definition 4.1 by an AI reviewer that did not write the proof. The comparison with He
  and Yu (their Conjecture 4.15) stays a proof on paper, resting on Theorem 4.8 of their
  preprint, so the result as a whole is still listed as partly machine-checked. Searched
  again for earlier work on 6 December 2026: nothing new. Kind, rank and grade unchanged.
- **Ultra-Euclidean pages: the division step is stated precisely.** The step that removes
  negative powers now gives the inverse of `T` modulo `Q` explicitly (`u = -h/c` for
  `Q = c + T·h`), says that the unit `T^k` changes only the quotient, and says that the
  step applies to every Laurent polynomial. The earlier wording ("`T` is invertible
  modulo `Q`") was too loose to follow. The argument and the Lean proof are unchanged.
- **Pages easier to read; no result changed.** Every result page now has a line of
  links under its title (idea of the proof, written proof where there is one, Lean
  statement, Lean proof). On the two pages about ultra-Euclidean functions the step
  showing that the function is Euclidean is written out in three steps; the argument is
  the same. The front page opens with three highlights, states once that one result is
  only partly machine-checked, folds the table of known results (the four rows for
  Dimitrov's Conjectures 4, 5, 6 and 8 share one row), gives the date of the last search
  for earlier work (5 December 2026), lists six proofs as studied by the author (the two
  on ultra-Euclidean functions are added), and gives the author's ORCID iD and the five
  Zenodo DOIs, which are in `CITATION.cff` as well. No statement, proof or grade
  changed.
- **Formulas display on every page.** A scan of all pages found eleven more files in
  which GitHub did not display some formulas (set braces dropped, or the formula shown as
  raw text): the pages of delta_primitive_two_primes, euler_liars_quarter,
  ku_kinarow_conj54, phi_psi_sigma_power_bound, qanalog_product_unimodality,
  relative_davenport_coset_difference, sigma0_shifted_squares_mod4, and the page and
  written proof of schwartz_eisenstein_isoperimetric and of
  tilted_r_polynomial_comparison. All formulas in those files now use GitHub's other
  delimiters. No word and no formula changed; a script compared them before and after.
  Every link between pages was checked as well, and none is broken. The Lean files are
  unchanged.

## 2026-12-05

- **Tree Product disproof: the written proof displays correctly and opens with the
  mathematics.** In [`PROOF.md`](conjectures/tree_product_linear_growth/PROOF.md) some
  formulas did not display on GitHub; all formulas now use GitHub's other delimiters. The
  paragraphs on how the file was reviewed and what changed between its versions moved from
  the top to a new section 9, and the items (P0) to (P3) are separate paragraphs. No word
  and no formula of sections 0 to 8 changed. One formula on the
  [cycle formula page](conjectures/cycle_consistency_probability/) had the same fault and
  is fixed the same way. The Lean files are unchanged.
- **Added: [a recursively differentiable quasigroup of order 18](conjectures/cgmn_recursive_mds_q18/)**,
  a partial result checked in Lean: the case q = 18, the last open case of the
  Couselo–González–Markov–Nechaev conjecture of 1998 on full recursive [4, 2, 3]_q codes.
  The other cases are earlier results of other people (q = 14 in a Zenodo note that is not
  refereed), so with them the conjecture holds for every q ∉ {2, 6}. The 1998 paper and the
  q = 42 paper could not be opened. The table was found by a computer search. Searched for
  earlier work on 5 December 2026: nothing on order 18. The known results each moved one
  place down in the order.
- **Ultra-Euclidean rings: the result also answers an earlier open problem.** The
  question settled by [Ultra-Euclidean functions: such rings need not be fields or
  polynomial rings](conjectures/ultra_euclidean_ring_not_poly/) had been asked before its
  source paper: by J. Elliott on MathOverflow (question 485986, January 2025), then as
  Problem 8.6 of J. Elliott and N. Epstein (arXiv:2501.11575). Found in the zbMATH search of
  5 December 2026; no earlier answer was found. The page now quotes both and says how the
  definitions match. The note on the older literature on both ultra-Euclidean pages now
  reflects that search. The proofs and the Lean files are unchanged.
- **zbMATH Open checked.** Every result listed as new was searched again in zbMATH Open
  and OpenAlex on 5 December 2026. Nothing earlier was found.
  [docs/prior-art.md](docs/prior-art.md) now lists this search.
- **Five results archived on Zenodo**, each as its own record with a DOI: the Tree
  Product disproof ([10.5281/zenodo.24858301](https://doi.org/10.5281/zenodo.24858301)),
  Kourovka problem 20.52, the odd half
  ([10.5281/zenodo.24858377](https://doi.org/10.5281/zenodo.24858377)), the Schwartz
  fold bound ([10.5281/zenodo.24858417](https://doi.org/10.5281/zenodo.24858417)), the
  cycle formula ([10.5281/zenodo.24858441](https://doi.org/10.5281/zenodo.24858441)) and
  the tilted R-polynomials
  ([10.5281/zenodo.24858461](https://doi.org/10.5281/zenodo.24858461)). Each record holds
  that result's folder as it stood at commit `ec9bc2d`, with what is needed to re-run the
  checker. The five pages now link to their records. Nothing about the results changed.
- **Google Scholar checked.** For every result listed as new, the works that Google
  Scholar lists as citing the source paper were read on 5 December 2026. Nothing was
  found beyond what the pages already credit. [docs/prior-art.md](docs/prior-art.md)
  now lists this search.
- **Wording.** The front page now calls the tilted R-polynomial result "partly
  machine-checked" (its core is checked in Lean, the rest is proved on paper), in
  the opening paragraph, the line of counts and the heading of its table. Nothing
  about the result changed.

## 2026-12-04

- **Schwartz's good colourings of the spheres 𝒯(β)** (R. E. Schwartz, arXiv:2208.05254,
  the setting of his Conjectures 1.3 and 1.4): added as a partial result, tenth in the
  order. Every good colouring of every 𝒯(β) has at least 3h(β) folds, so η ≥ 9/2,
  attained on every 𝒯(n); on 𝒯(1 + nα) at least (9n + 3)/2 folds. Everything the written
  proof establishes about good colourings is checked in Lean as one `Claim` in six parts;
  not in Lean are Schwartz's unproved remark that the spheres of his Theorem 1.2 are
  exactly the 𝒯(β), on which "9/2 is the best constant" rests, and two real-number
  restatements. **Both conjectures stay open.** The case β = n of the first bound is
  Theorem 1.1 of Fernando, Dhananjaya, Ranasinghe and Priyadarshani (arXiv:2611.12065),
  credited on its page. Searched for earlier work on 3 December and again on 4 December
  2026 (22:48 to 23:03 UTC): nothing else found. To keep the order without a gap,
  Dimitrov's Conjectures 2 and 9 and Kourovka problem 20.52 moved up one place, to
  seventh, eighth and ninth; seventh place was free.
- **Tilted R-polynomials: the combinatorial core is now checked in Lean.** The result
  stays a proof on paper (label `written` → `lean-partial`, still in the table of
  results proved on paper), but 26 Lean files now prove, with no hypothesis, that for
  every reflection ordering the path formula of Gao, Gao and Gao's Conjecture 6.23
  satisfies the four rules of their Proposition 6.19 and is the only family that does,
  that the numbers of increasing marked paths do not depend on the reflection ordering
  (the type A case of a 1999 theorem of Brenti, Fomin and Postnikov, proved directly),
  and Lemma 3 of the written proof. The checker accepts them with the three standard
  axioms. Not in Lean: that proposition itself (the point counts of the varieties obey
  the rules; cited from their preprint) and all of the comparison with He and Yu. The
  Lean statement was compared with the papers by an AI session that wrote none of the
  Lean. Searched again for earlier work on 4 December 2026 (22:54 to 23:04 UTC): nothing
  new. Kind, outcome and grade unchanged; the front page and `CITATION.cff` now say that
  one part of this result is checked in Lean.
- **Flag layered families: the general statements are now checked in Lean.** The
  general construction (every rank q ≥ 1), its transfer corollary, the rate
  2m − O(m^{3/4}) for every r ≥ 3, failure of the conjecture for every r ≥ 3, and the step
  from "layered families have unboundedly many layers per point" to "no linear bound
  uniform in r" were proved on paper only; they are now accepted by the checker together
  with the statement for triples, in the result's own folder under one `Claim`. Still not
  machine-checked: one consequence rests on the cited theorem of 2010 (Eisenbrand, Hähnle,
  Razborov, Rothvoß). The kind (partial) and the grade are unchanged; earlier work was
  searched for again on 4 December 2026 and none was found.
- **Wording.** The section "What these results are" on the front page was rewritten
  to say what the results are before what they are not. No claim was added; the
  remarks that most results are small and are not famous problems were removed.
- **Wording.** The status note on the front page and the opening of the Tree Product
  page were rewritten to state plainly what the Lean check establishes. No claim was
  added or removed.
- **Front page corrected.** One sentence still said that two results had no machine
  check of the whole proof; since the Tree Product disproof is checked in Lean as a
  whole, only one does (the tilted R-polynomials). The note on which proofs I have
  studied now names four, and the summary in `CITATION.cff` mentions the result proved
  on paper.
- **Ku's Conjecture 5.4 moved to the known results.** The disproof listed here since
  27 November was published first by someone else: the GitHub repository
  `vixhal-baraiya/k-in-a-row-conjectures`, created on 25 November 2026 at 20:39 UTC,
  gives sets of 2k+2 points for k = 6, 9, ..., 33 and 39, about fifteen hours before
  the proof here. Found on 4 December 2026 by a wider search of public collections;
  its page now credits it. The Lean proof stays.
- **Kourovka problem 20.52: a public claim on the rest of the problem.** An
  unrefereed note of 28 November 2026 (`MortisQAQ/kourovka-20-52`) says that no group
  of odd order has deficiency 262,144 = 16 · 2¹⁴, which would answer the problem in the
  negative. It is consistent with the partial result here and has not been checked
  here. Its row and page now say so.
- **The Tree Product Conjecture for linear growth is now checked in Lean as a whole.**
  The page of the morning (below) listed it as a written proof with one part in Lean.
  The whole disproof is now proved in Lean: `Statement.lean` states Conjecture 14 for
  finite graphs, as the paper does, and `Claim` contains its negation;
  `Proof.lean` and twelve helper files (about 2,900 lines) prove `result : Claim`, and
  the checker accepts it with the three standard axioms. The Lean statement was
  compared with the paper's TeX by a review that wrote none of the Lean files. The
  result moved from the table of results proved on paper to the full resolutions,
  still first. The written proof stays as the readable argument, with its status
  paragraphs updated; the Lean files of the first check are kept as `Core.lean`.
  Searched again for earlier work on 4 December 2026 (20:01 to 20:20 UTC): nothing new
  on the case d = 1.
- **The Tree Product Conjecture for linear growth** (Conjecture 14 of Campbell,
  Distel, Gollin, Harvey, Hendrey, Hickingbotham, Mohar and Wood, arXiv:2210.13720, the
  case d = 1): disproved, and listed as a full resolution, first in the order. The
  cases d ≥ 2 had been disproved earlier by others (arXiv:2607.03041,
  arXiv:2608.04659); two partial positive results for d = 1 by others are credited on
  its page.
  - **It is a written proof. The disproof as a whole is not machine-checked.** It was
    read line by line by two separate sessions that did not write it, on 3 and
    4 December 2026; neither found a hole. The Lean checker accepts only one part: the
    one-dimensional core of Lemma L, the multi-scale step. The author of the proof and
    both reviewers are the same AI model, which is weaker than three independent
    readers.
  - It is listed in the table of results proved on paper, not among the results
    checked in Lean. The index script and the guide for adding a result now allow a
    result proved on paper to carry `"lean_part"`, one sentence saying which part of
    its proof is checked in Lean; such a result has the label `lean-partial` and holds
    `Statement.lean` and `Proof.lean` for that part. The sentences on the front page
    and in `docs/verification.md` that said only one result had no machine check were
    changed to stay true.
  - Searched for earlier solutions on 3 December and again on 4 December 2026; nothing
    found. Google Scholar and the keyword search of Semantic Scholar could not be
    reached.
  - The order of the front page changed: this result is first, and the results ranked
    1 to 6 before moved down one place each. (The order had no seventh place; that gap
    is closed.)

## 2026-12-02

- **Every result searched again for earlier work**, with sources that were not open
  before: a citation index (OpenAlex, which also covers Zenodo), Crossref, zbMATH, the
  full aiXiv corpus, Zenodo by title and subject, and more public collections of
  machine-found proofs. Details in [docs/prior-art.md](docs/prior-art.md). Changes:
  - **Stable consecutive patterns** moved from new to known. Alex Chengyu Li disproved
    the conjecture on Zenodo on 7 September 2026 (DOI 10.5281/zenodo.22568329), with a
    full description of the stable patterns. The proof here was found independently and
    is, as far as we know, the first one checked in Lean; the result is his.
  - **Restricting a positively expansive map** moved from new to known. Through a
    duality theorem in the source paper itself, the statement is the same as Lemma
    3.5(ii) of M. Wibmer, "Expansive dynamics on profinite groups" (arXiv:2008.00755,
    2020). Nobody was found to have written the step down, but the content was
    published first.
  - **Kourovka problem 20.52, the odd half** is now graded "partly anticipated". Alper
    Ferudun's note of 27 October 2026 (Zenodo, DOI 10.5281/zenodo.23685551) already
    covers every m in which 2 occurs to an odd power, up to 2¹¹⁹, case by case. The
    family that covers all of them is new here; the repository `TRBF/kogaion` noted the
    same family independently on the same day. The Kourovka Notebook (arXiv:1401.0300v51,
    30 November 2026) now cites this result.
  - **Flag layered families**: the credit for the disproof was corrected. It was first
    given in a note by IRSI dated 8 November 2026, before the Lean proof of `rterzini`
    (29 November). The lower bounds proved here are unchanged and still found nowhere
    else.
  - **Dimitrov's Conjecture 2** went from "less sure" to "fairly sure": the group whose
    unfinished work was the reason for doubt finished its proof on 30 November, after
    this repository was public.
  - **The two ultra-Euclidean results**: the gap in the search (older literature) is
    mostly closed; three older papers that could not be read in full are named on their
    pages.
  - Others published the same answers after this repository was public, which does not
    change their grades: Dimitrov's Conjectures 9 and 2 (29 and 30 November), the
    ultra-Euclidean refinement conjecture (2 December), Ku's Conjecture 5.4
    (30 November).
- **The front page no longer has a "New?" column.** One line above the tables says what
  was searched and when. A result with a stated reason for doubt about being first has
  a short note under it, marked ⚠. The grades are still on each result's own page.
  Known results now number thirteen, and the order of the tables changed accordingly.

## 2026-11-29

- **Tilted R-polynomials in type A** (Conjecture 6.23 of Gao, Gao and Gao, and
  Conjecture 4.15 of He and Yu): proved on paper, reviewed twice by separate sessions,
  and listed as a full resolution of both conjectures.
  - **This is the first result here without a Lean proof.** No machine has checked it.
    It has a table of its own on the front page and is not counted among the results
    checked in Lean. The front page, the guides in `docs/` and the index script were
    changed to allow this one kind of exception and to keep it marked.
  - It rests on theorems of the two source preprints, which are not refereed. They
    were tested by computer on small cases. The first review did not read their
    proofs. The second review read the proofs behind the statements taken from Gao,
    Gao and Gao and raised no objection; it did not check the classical facts those
    proofs start from.
  - Correction during the second review: two numbers under which the proof cited the
    paper of Gao, Gao and Gao were wrong (Definition 2.20 for 2.16, Lemma 2.16 for
    2.12), and the first review had passed them. They were corrected before the page
    was published. No statement and no step of the proof changed.
  - Searched for earlier solutions five times on the day it was added; nothing found.
- **Flag layered families of triples**: accepted by the checker and reviewed. Listed as
  a partial result, and it is a follow-up to someone else's disproof. The conjecture of
  Benedetti and Menara (arXiv:2611.08071, Conjecture 7.1) was disproved earlier the same
  evening by the GitHub user `rterzini` (pull request 112799 of
  `lefttosolve2/open-math-agents`), with one family of triples. The result here says how
  far the conjecture fails: for triples, by a factor that comes arbitrarily close to 2.
  - This is the first page that also has statements proved on paper only, next to the
    machine-checked one. The page says which is which.
  - Correction during review: the first write-up also claimed an upper bound (at most
    2m − 4 layers for triples) as new. That was wrong. The review found Salem
    Levinstein's note of 25 November 2026 (`s66lem/conjectures`, Zenodo record
    24536099), which already has the stronger 2m − 5. The claim was removed, and the
    bound is credited to him.
  - The eleven known results each moved down one place in the order.

## 2026-11-27

- **Final check before release.** Every result called new was searched again for
  earlier solutions. One change:
  - **The divisor sum over shifted squares** moved from new to known. Qianghao Wu
    published a Lean proof of a stronger statement on the morning of 27 November 2026
    (`KenWuqianghao/kenwu-lab`, Zenodo DOI 10.5281/zenodo.24580854). The proof here had
    been checked about fourteen hours earlier and was found independently, but it was
    not public, so theirs is the first published proof.
  - The other nine full results and the partial result kept their grades.
- **Kourovka problem 20.52, the odd half**: accepted by the checker and reviewed. Listed
  as a partial result; the problem stays open.
  - Correction during review: the first working note said the problem had no
    literature. That was wrong. The review found the 2013 paper the question comes from
    (Buckley and MacHale), which already has every m below 512. The paper was then read
    in full, and the result was graded "fairly sure" to be new for the infinite family.
- **Stable consecutive patterns**: reviewed. Graded "less sure" to be new, for the two
  reasons given on its page.
- This repository was assembled from the private working repository. The Lean files
  were copied unchanged.
- **Comments tidied in two results** (the Δ-primitive result and the ultra-Euclidean
  ring result): out-of-date comments in their Lean files were rewritten. No statement
  and no proof changed; with comments removed the files are identical to before. Both
  were re-checked, and their pages show the new fingerprints.

## 2026-11-26

- Twenty results accepted by the checker over 25 and 26 November.
- **Reclassified as known, after review:** nine of them had been done before, in public
  collections of machine-found proofs or in earlier papers. They are kept as known
  results and credited to whoever was first.
- **Re-check against other collections of machine-found proofs.** Every result still
  called new was searched again in the places listed in
  [docs/prior-art.md](docs/prior-art.md). Two changes:
  - **Dimitrov's Conjecture 7** moved from new to known: another group's public record
    says it was proved and checked there twelve days earlier.
  - **Dimitrov's Conjecture 2** stays new but dropped to "less sure".

## 2026-11-25

- **Dimitrov's Conjecture 1** accepted by the checker: the first result, used to set up
  the checking process. It was later found to have a public Lean proof from
  September 2026 and is listed as known.
