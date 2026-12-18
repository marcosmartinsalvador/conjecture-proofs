import conjectures.white_genus.Statement
import conjectures.white_genus.Lower
import conjectures.white_genus.Even
import conjectures.white_genus.N1
import conjectures.white_genus.N1b
import conjectures.white_genus.OddK
import conjectures.white_genus.Gap

/-!
# White's conjecture: the lower bound, and the upper bound for `m`, `n` odd

* lower bound, all `l ≥ m ≥ n ≥ 1`: `WhiteGenus.lower_bound` (`Lower.lean`);
* upper bound, `m + n ≡ 2 (mod 4)`, `n ≥ 3`: `WhiteGenus.isMin_even_k` (`Even.lean`);
* upper bound, `m + n ≡ 2 (mod 4)`, `n = 1`: `WhiteGenus.isMin_n1` (`N1.lean`);
* upper bound, `4 ∣ m + n`, `n = 1`: `WhiteGenus.isMin_n1b` (`N1b.lean`);
* upper bound, `4 ∣ m + n`, `n ≥ 3`, `m = n + 2`: `WhiteGenus.isMin_gap` (`Gap.lean`);
* upper bound, `4 ∣ m + n`, `n ≥ 3`, `m ≥ n + 6`: `WhiteGenus.isMin_odd_k` (`OddK.lean`).

For `m`, `n` odd with `4 ∣ m + n` and `m ≥ n`, the difference `m - n` is `2` modulo `4`, so
it is `2` or at least `6`.
-/

open WhiteGenus

theorem result : Claim := by
  refine ⟨fun l m n hn hnm hml R => lower_bound hn hnm hml R, ?_⟩
  intro l m n hn hnm hml hm2 hn2
  by_cases h2 : (m + n) % 4 = 2
  · rcases Nat.lt_or_ge n 3 with h3 | h3
    · obtain rfl : n = 1 := by omega
      obtain ⟨R, hR⟩ := isMin_n1 l m hml (by omega)
      exact ⟨R, hR⟩
    · obtain ⟨R, hR⟩ := isMin_even_k l m n h3 hnm hml hm2 hn2 (by omega)
      exact ⟨R, hR⟩
  · have h0 : (m + n) % 4 = 0 := by omega
    rcases Nat.lt_or_ge n 3 with h3 | h3
    · obtain rfl : n = 1 := by omega
      obtain ⟨R, hR⟩ := isMin_n1b l m hml (by omega)
      exact ⟨R, hR⟩
    · by_cases hg : m = n + 2
      · obtain ⟨R, hR⟩ := isMin_gap l m n h3 hml hn2 hg
        exact ⟨R, hR⟩
      · obtain ⟨R, hR⟩ := isMin_odd_k l m n h3 hml hm2 hn2 h0 (by omega)
        exact ⟨R, hR⟩
