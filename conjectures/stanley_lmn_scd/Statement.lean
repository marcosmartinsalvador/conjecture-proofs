import Mathlib

/-!
# Symmetric chain decompositions of L(m,n) for fixed m and large n

`L(m,n)` is the set of weakly increasing `m`-tuples with entries in `{0, ..., n}`, ordered
componentwise (equivalently: partitions with at most `m` parts, each at most `n`, ordered by
inclusion of diagrams). The rank of a tuple is the sum of its entries; the top rank is `m * n`.

Stanley (1980) asked whether `L(m,n)` is always a symmetric chain order: can it be split into
chains, each of which has exactly one element of each rank `r, r + 1, ..., m * n - r` for some `r`?

The claim proved here: for every `m ≥ 5` the answer is yes for all sufficiently large `n`.
(For `m ≤ 4` it is known for every `n`.)
-/

namespace StanleyLmn

/-- `L(m,n)`: weakly increasing `m`-tuples with entries in `{0, ..., n}`, ordered componentwise. -/
abbrev L (m n : ℕ) : Type := {y : Fin m → Fin (n + 1) // Monotone y}

/-- The rank of a tuple: the sum of its entries. -/
def rank {m n : ℕ} (y : L m n) : ℕ := ∑ a, (y.1 a : ℕ)

/-- `D` is a symmetric chain decomposition of `L(m,n)`: every element lies in exactly one member of
`D`, and every member of `D` is a chain whose ranks are `r, r + 1, ..., m * n - r` for some `r`. -/
def IsSymmetricChainDecomposition (m n : ℕ) (D : Finset (Finset (L m n))) : Prop :=
  (∀ y : L m n, ∃! C, C ∈ D ∧ y ∈ C) ∧
    ∀ C ∈ D, IsChain (· ≤ ·) (C : Set (L m n)) ∧
      ∃ r, 2 * r ≤ m * n ∧ C.image rank = Finset.Icc r (m * n - r)

end StanleyLmn

/-- For every fixed `m ≥ 5` and all sufficiently large `n`, the poset `L(m,n)` has a symmetric
chain decomposition. -/
def Claim : Prop :=
  ∀ m : ℕ, 5 ≤ m → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ D : Finset (Finset (StanleyLmn.L m n)), StanleyLmn.IsSymmetricChainDecomposition m n D
