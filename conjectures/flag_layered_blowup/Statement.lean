import Mathlib

/-!
# Flag layered families: the triples, the general blow-up, and the rate for every rank

Source of the definitions: B. Benedetti and G. Menara, *Diameter bounds for complexes
that are close to flag or close to normal*, arXiv:2611.08071v1 (5 Nov 2026), Sections 2
and 7.

* "a 1-layered family of r-sets is a set of r-subsets of a finite set, partitioned into
  nonempty layers L_0, ..., L_N, such that for every nonempty S the set of t with
  S ⊆ F for some F ∈ L_t is an interval" (`IsOneLayered`);
* such a family "is flag if no facet lies in an (r+1)-clique of the graph whose edges
  are the pairs of vertices contained in a common facet" (`IsFlag`).

Their Conjecture 7.1 says that a flag 1-layered family of r-subsets of an m-set has at
most `m - r + 1` layers. The conjecture is false, and the disproof is not ours: first a
note by IRSI (irsi.ai, dated 8 November 2026, one family of triples with 29 layers on
30 points, written proof), then a Lean proof of a counterexample of that size by GitHub
user rterzini (pull request 112799 of `lefttosolve2/open-math-agents`, 29 November 2026).
The upper bound 2^(r-2)(m-r)+1 is S. Levinstein's.

`Claim` is the conjunction of the following statements (the written proofs are in
`PROOF.md`; `README.md` says what each one means):
* `TripleClaim`: for every `k ≥ 1` there is a flag 1-layered family of 3-subsets of an
  m-set with N layers and `2 * k * m < k * N + m`, that is, `N > (2 - 1/k) * m` (the
  conjecture would give `N ≤ m - 2`).
* `BlowupClaim` (the blow-up, every `q ≥ 1`): a 1-layered family of `q`-subsets of
  `Fin n` with `t ≥ 1` layers and `f` members gives, for every `s ≥ 1`, a flag 1-layered
  family of `(q+1)`-subsets of `Fin (n s + f)` with `s (t - 1) + q (s - 1) + 1` layers.
* `TransferClaim`: for such a family there is `C` with: for every `m`, a flag 1-layered
  family of `(q+1)`-subsets of `Fin m` with `N` layers and `(t + q - 1) m ≤ n N + C`.
* `UnboundedRatio ↔ NoUniformLinearBound`: flag families (of all ranks `r ≥ 1`) have no
  bound `N ≤ A m` with `A` independent of the rank, if and only if 1-layered families (of
  ranks `q ≥ 1`) have unboundedly many layers per vertex. `PROOF.md` gets the right-hand
  side from a cited 2010 theorem (Eisenbrand, Hähnle, Razborov and Rothvoß); that step
  stays written and is not stated here.
* `RateClaim`: for every `r ≥ 3` there is `C` such that for every `m` some flag 1-layered
  family of `r`-subsets of `Fin m` has `N` layers with `(2m - N)^4 ≤ C m^3` (truncated
  subtraction), that is `Φ(m, r) ≥ 2m - O(m^(3/4))`.
* `FailsEveryR`: for every `r ≥ 3` and `k ≥ 1` some flag 1-layered family of `r`-subsets
  of `Fin m` has `N > (2 - 1/k) m` layers (the conjecture would give `N ≤ m - r + 1`).
-/

/-- `L t` is the set of members of layer `t` of a family of `r`-subsets of `V` with `N`
layers. The family is 1-layered: every layer is nonempty, every member has `r` elements,
no set is a member of two layers, and for every nonempty `S` the layers that have a
member containing `S` form an interval. -/
def IsOneLayered {V : Type} (r : ℕ) {N : ℕ} (L : Fin N → Set (Finset V)) : Prop :=
  (∀ t, (L t).Nonempty) ∧
  (∀ t, ∀ F ∈ L t, F.card = r) ∧
  (∀ t t', ∀ F, F ∈ L t → F ∈ L t' → t = t') ∧
  (∀ S : Finset V, S.Nonempty → ∀ a b c : Fin N, a ≤ b → b ≤ c →
    (∃ F ∈ L a, S ⊆ F) → (∃ F ∈ L c, S ⊆ F) → ∃ F ∈ L b, S ⊆ F)

/-- Two different vertices are adjacent if some member of the family contains both. -/
def Adjacent {V : Type} {N : ℕ} (L : Fin N → Set (Finset V)) (u v : V) : Prop :=
  u ≠ v ∧ ∃ t, ∃ F ∈ L t, u ∈ F ∧ v ∈ F

/-- The family is flag: no member `F` has a vertex `w` outside it that is adjacent to
every vertex of `F` (so that `F` and `w` would form a clique with one vertex more). -/
def IsFlag {V : Type} {N : ℕ} (L : Fin N → Set (Finset V)) : Prop :=
  ∀ t, ∀ F ∈ L t, ¬ ∃ w, w ∉ F ∧ ∀ u ∈ F, Adjacent L u w

/-- For every `k ≥ 1` there is a flag 1-layered family of 3-subsets of `Fin m` with `N`
layers such that `2 * k * m < k * N + m`. -/
def TripleClaim : Prop :=
  ∀ k : ℕ, 0 < k → ∃ (m N : ℕ) (L : Fin N → Set (Finset (Fin m))),
    IsOneLayered 3 L ∧ IsFlag L ∧ 2 * k * m < k * N + m

def BlowupClaim : Prop :=
  ∀ (q n t s : ℕ), 1 ≤ q → 1 ≤ t → 1 ≤ s →
    ∀ L : Fin t → Set (Finset (Fin n)), IsOneLayered q L →
      ∃ L' : Fin (s * (t - 1) + q * (s - 1) + 1) →
          Set (Finset (Fin (n * s + (⋃ τ, L τ).ncard))),
        IsOneLayered (q + 1) L' ∧ IsFlag L'

def TransferClaim : Prop :=
  ∀ (q n t : ℕ), 1 ≤ q → 1 ≤ t → ∀ L : Fin t → Set (Finset (Fin n)), IsOneLayered q L →
    ∃ C : ℕ, ∀ m : ℕ, ∃ (N : ℕ) (L' : Fin N → Set (Finset (Fin m))),
      IsOneLayered (q + 1) L' ∧ IsFlag L' ∧ (t + q - 1) * m ≤ n * N + C

/-- 1-layered families have unboundedly many layers per vertex. -/
def UnboundedRatio : Prop :=
  ∀ A : ℕ, ∃ (q n t : ℕ) (L : Fin t → Set (Finset (Fin n))),
    1 ≤ q ∧ IsOneLayered q L ∧ A * n < t

/-- No bound `N ≤ A m` holds for all flag 1-layered families of all ranks `r ≥ 1`. -/
def NoUniformLinearBound : Prop :=
  ¬ ∃ A : ℕ, ∀ (r m N : ℕ) (L : Fin N → Set (Finset (Fin m))),
    1 ≤ r → IsOneLayered r L → IsFlag L → N ≤ A * m

/-- `Φ(m, r) ≥ 2m - O(m^(3/4))` for every fixed `r ≥ 3`. -/
def RateClaim : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ C : ℕ, ∀ m : ℕ, ∃ (N : ℕ) (L : Fin N → Set (Finset (Fin m))),
    IsOneLayered r L ∧ IsFlag L ∧ (2 * m - N) ^ 4 ≤ C * m ^ 3

/-- For every `r ≥ 3` and `k ≥ 1`: a flag 1-layered family of `r`-sets with more than
`(2 - 1/k) m` layers on `m` vertices. -/
def FailsEveryR : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∀ k : ℕ, 0 < k → ∃ (m N : ℕ) (L : Fin N → Set (Finset (Fin m))),
    IsOneLayered r L ∧ IsFlag L ∧ 2 * k * m < k * N + m

def Claim : Prop := TripleClaim ∧ BlowupClaim ∧ TransferClaim ∧ (UnboundedRatio ↔ NoUniformLinearBound) ∧ RateClaim ∧ FailsEveryR
