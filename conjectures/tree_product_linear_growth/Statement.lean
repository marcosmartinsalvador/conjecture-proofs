import Mathlib

/-!
This file does NOT state the disproof of the Tree Product Conjecture. It states the
one-dimensional core of Lemma L of `PROOF.md` (Steps 2 to 5 of its proof): a statement
about two integer sequences on an interval with a dyadic pattern of sub-intervals. No
graph and no tree appears. The rest of `PROOF.md` is a written proof.

Dictionary with `PROOF.md`, section 4. The string of an atom `A` has `N = 2^M`
sub-atoms of length `s = M * e` (so `e = s / M` is the length of a gap of level 0).
Positions `0, 1, ..., clusterLen M e M` are the base vertices of the string, from the
left end of the first sub-atom to the right end of the last one. `p x` is the number of
the projection of the image of `x` on the tree path, `d x` its distance from that
path. `K = g * h` is taken to be an integer (replace `h` by its ceiling). `P` bounds
the progress of every sub-atom (`P = η s` rounded down, and `η ≤ 1/(32 K)`).
-/

/-- Length (number of edges) of a cluster of level `j`: `2^j` atoms of length `M * e`
in a row, two neighbouring clusters of level `i` being joined by a gap of `2^i * e`
edges. In closed form `clusterLen M e j = 2^j * (M * e) + j * 2^(j-1) * e`. -/
def clusterLen (M e : ℕ) : ℕ → ℕ
  | 0 => M * e
  | j + 1 => 2 * clusterLen M e j + 2 ^ j * e

/-- Every atom of the cluster of level `j` that starts at position `o` makes progress
at most `P` along the path: an atom occupies `[a, a + M * e]` and
`|p (a + M * e) - p a| ≤ P`. -/
def AtomProgress (M e P : ℕ) (p : ℕ → ℤ) : ℕ → ℕ → Prop
  | 0, o => |p (o + M * e) - p o| ≤ (P : ℤ)
  | j + 1, o => AtomProgress M e P p j o ∧
      AtomProgress M e P p j (o + clusterLen M e j + 2 ^ j * e)

/-- The one-dimensional core of Lemma L (`PROOF.md`, section 4, Step 5 for the string).

Hypotheses, on the positions `0..clusterLen M e M`:
* `p` changes by at most 1 per step, and only at steps both of whose ends have `d = 0`
  (property (P1));
* `d` changes by at most 1 per step;
* the count of Step 1: on every interval `[u, v]` on which `p` has range at most `R`,
  at most `K * (R + 2 * lam)` positions have `d ≤ lam`, for every `lam ≥ 1`;
* every atom makes progress at most `P`, where `32 * K * P ≤ M * e`.

Conclusion: the progress of `p` over the whole string is at most
`2^M * P + 3 * k * 2^(M-1) * e`, that is `η N s + 3 k N s / (2 M)`. -/
def Claim : Prop :=
  ∀ (M e K k P : ℕ) (p : ℕ → ℤ) (d : ℕ → ℕ),
    1 ≤ e → 1 ≤ K → 528 * K ≤ 2 ^ k → 32 * k ≤ M → 24 * k * K ≤ M →
    32 * K * P ≤ M * e →
    (∀ x, x < clusterLen M e M → |p (x + 1) - p x| ≤ 1) →
    (∀ x, x < clusterLen M e M → p (x + 1) ≠ p x → d x = 0 ∧ d (x + 1) = 0) →
    (∀ x, x < clusterLen M e M → d (x + 1) ≤ d x + 1 ∧ d x ≤ d (x + 1) + 1) →
    (∀ u v lam R : ℕ, u ≤ v → v ≤ clusterLen M e M → 1 ≤ lam →
      (∀ x y, u ≤ x → x ≤ v → u ≤ y → y ≤ v → p y - p x ≤ (R : ℤ)) →
      ((Finset.Icc u v).filter (fun x => d x ≤ lam)).card ≤ K * (R + 2 * lam)) →
    AtomProgress M e P p M 0 →
    |p (clusterLen M e M) - p 0| ≤ ((2 ^ M * P + 3 * k * 2 ^ (M - 1) * e : ℕ) : ℤ)
