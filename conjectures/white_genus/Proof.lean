import conjectures.white_genus.Statement
import conjectures.white_genus.Lower
import conjectures.white_genus.BothOdd
import conjectures.white_genus.N1Even
import conjectures.white_genus.Sec7
import conjectures.white_genus.Sec8Low
import conjectures.white_genus.BothEven
import conjectures.white_genus.OddEven
import conjectures.white_genus.N1Rest

/-!
# White's conjecture: the genus of `K_{l,m,n}` for all `l ≥ m ≥ n ≥ 1`

* lower bound, all `l ≥ m ≥ n ≥ 1`: `WhiteGenus.lower_bound` (`Lower.lean`);
* upper bound, `m` and `n` odd: `WhiteGenus.isMin_both_odd` (`BothOdd.lean`; the five cases
  `Even.lean`, `N1.lean`, `N1b.lean`, `Gap.lean`, `OddK.lean`);
* upper bound, `m ≡ 2 (mod 4)`, `n` odd, `n ≥ 3`: `WhiteGenus.isMin_sec7` (`Sec7.lean`);
* upper bound, `4 ∣ m`, `n` odd, `n ≥ 3`: `WhiteGenus.isMin_sec8` (`Sec8Low.lean`, with
  `Sec8.lean` for `l ≥ m + 2`);
* upper bound, `n = 1`, `m = 2`: `WhiteGenus.isMin_l21` (`N1Even.lean`);
* upper bound, `n = 1`, `m ≥ 4` even, `l ≢ 2 (mod 4)`: `WhiteGenus.isMin_n1_even`
  (`N1Even.lean`);
* upper bound, `n = 1`, `m ≥ 4` even, `l ≡ 2 (mod 4)`: `WhiteGenus.isMin_n1_rest`
  (`N1Rest.lean`);
* upper bound, `m` and `n` both even: `WhiteGenus.isMin_both_even` (`BothEven.lean`);
* upper bound, `m` odd, `n` even: `WhiteGenus.isMin_odd_even` (`OddEven.lean`).
-/

open WhiteGenus

theorem result : Claim := by
  refine ⟨fun l m n hn hnm hml R => lower_bound hn hnm hml R, ?_⟩
  intro l m n hn hnm hml
  rcases Nat.mod_two_eq_zero_or_one n with hn0 | hn2
  · rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
    · obtain ⟨R, hR⟩ := isMin_both_even l m n (by omega) hnm hml hm0 hn0
      exact ⟨R, hR⟩
    · obtain ⟨R, hR⟩ := isMin_odd_even l m n (by omega) hnm hml hm1 hn0
      exact ⟨R, hR⟩
  rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
  · rcases Nat.lt_or_ge n 3 with h3 | h3
    · obtain rfl : n = 1 := by omega
      by_cases hm2 : m = 2
      · subst hm2
        obtain ⟨R, hR⟩ := isMin_l21 l hml
        exact ⟨R, hR⟩
      · by_cases hl : l % 4 = 2
        · obtain ⟨R, hR⟩ := isMin_n1_rest l m (by omega) hm0 hml hl
          exact ⟨R, hR⟩
        · obtain ⟨R, hR⟩ := isMin_n1_even l m (by omega) hm0 hml hl
          exact ⟨R, hR⟩
    · by_cases hm4 : m % 4 = 2
      · obtain ⟨R, hR⟩ := isMin_sec7 l m n h3 hnm hml hm4 hn2
        exact ⟨R, hR⟩
      · obtain ⟨R, hR⟩ := isMin_sec8 l m n h3 hnm hml (by omega) hn2
        exact ⟨R, hR⟩
  · obtain ⟨R, hR⟩ := isMin_both_odd l m n hn hnm hml hm1 hn2
    exact ⟨R, hR⟩
