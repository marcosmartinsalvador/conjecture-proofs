import conjectures.white_genus.Even
import conjectures.white_genus.N1
import conjectures.white_genus.N1b
import conjectures.white_genus.OddK
import conjectures.white_genus.Gap

/-!
# White's value when the two smaller parts are odd

The five cases of the first part, joined:

* `m + n ≡ 2 (mod 4)`, `n ≥ 3`: `isMin_even_k` (`Even.lean`);
* `m + n ≡ 2 (mod 4)`, `n = 1`: `isMin_n1` (`N1.lean`);
* `4 ∣ m + n`, `n = 1`: `isMin_n1b` (`N1b.lean`);
* `4 ∣ m + n`, `n ≥ 3`, `m = n + 2`: `isMin_gap` (`Gap.lean`);
* `4 ∣ m + n`, `n ≥ 3`, `m ≥ n + 6`: `isMin_odd_k` (`OddK.lean`).

For `m`, `n` odd with `4 ∣ m + n` and `m ≥ n`, the difference `m - n` is `2` modulo `4`, so
it is `2` or at least `6`.
-/

namespace WhiteGenus

/-- White's value is reached whenever `l ≥ m ≥ n ≥ 1` and `m`, `n` are odd. -/
theorem isMin_both_odd (l m n : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m) (hml : m ≤ l) (hm2 : m % 2 = 1)
    (hn2 : n % 2 = 1) : ∃ R : Rot l m n, IsMin R := by
  by_cases h2 : (m + n) % 4 = 2
  · rcases Nat.lt_or_ge n 3 with h3 | h3
    · obtain rfl : n = 1 := by omega
      exact isMin_n1 l m hml (by omega)
    · exact isMin_even_k l m n h3 hnm hml hm2 hn2 (by omega)
  · have h0 : (m + n) % 4 = 0 := by omega
    rcases Nat.lt_or_ge n 3 with h3 | h3
    · obtain rfl : n = 1 := by omega
      exact isMin_n1b l m hml (by omega)
    · by_cases hg : m = n + 2
      · exact isMin_gap l m n h3 hml hn2 hg
      · exact isMin_odd_k l m n h3 hml hm2 hn2 h0 (by omega)

end WhiteGenus
