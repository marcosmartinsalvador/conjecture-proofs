import Mathlib

/-!
# Integer Heffter array sets of width three and five

An `IHS(m, k; c)` is a set of `c` full `m × k` rectangles of integers such that every row
and every column of every rectangle sums to zero, and each of `1, 2, …, m k c` is the
absolute value of exactly one entry of the set (as in Morini and Pellegrini,
arXiv:2510.08302v1; see `source.md`). Since there are exactly `m k c` entries, this forces
every entry to be nonzero with absolute value at most `m k c`.

`Claim` is Theorem 1 of `PROOF.md`: for `c ≥ 1`, `m` odd and `m k c ≡ 0` or `3 (mod 4)`, an
`IHS(m, k; c)` exists when `k = 3` and `m ≥ 5`, and when `k = 5` and `m ≥ 7`. This contains
Problems 1 and 2 of Morini and Pellegrini.
-/

/-- `A` is an `IHS(m, k; c)`: `A b i j` is the entry in row `i` and column `j` of the `b`-th
rectangle. Rows and columns sum to zero, and each `n` with `1 ≤ n ≤ m k c` is the absolute
value of exactly one entry. -/
def IsIHS (m k c : ℕ) (A : Fin c → Fin m → Fin k → ℤ) : Prop :=
  (∀ b i, ∑ j, A b i j = 0) ∧
  (∀ b j, ∑ i, A b i j = 0) ∧
  ∀ n : ℕ, 1 ≤ n → n ≤ m * k * c →
    ∃! p : Fin c × Fin m × Fin k, (A p.1 p.2.1 p.2.2).natAbs = n

/-- For `c ≥ 1`, `m` odd and `m k c ≡ 0, 3 (mod 4)`, an `IHS(m, k; c)` exists when `k = 3`
and `m ≥ 5`, and when `k = 5` and `m ≥ 7`. -/
def Claim : Prop :=
  ∀ m k c : ℕ, 1 ≤ c → Odd m → ((m * k * c) % 4 = 0 ∨ (m * k * c) % 4 = 3) →
    ((k = 3 ∧ 5 ≤ m) ∨ (k = 5 ∧ 7 ≤ m)) →
    ∃ A : Fin c → Fin m → Fin k → ℤ, IsIHS m k c A
