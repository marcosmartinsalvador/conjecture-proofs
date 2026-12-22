import conjectures.white_genus.TablesM
import conjectures.white_genus.TablesN
import conjectures.white_genus.SeedsOne

/-!
# The last case with `n = 1`: `m ≥ 4` even and `l ≡ 2 (mod 4)`

A map with no slack is needed for `l = m` when `m ≡ 2 (mod 4)` (`TablesM.lean`) and for
`l = m + 2` when `4 ∣ m` (`TablesN.lean`); the sizes 4, 6 and 8 are in `SeedsOne.lean`.  All
larger `l` follow with `Good.isMin_from`.
-/

namespace WhiteGenus

/-- `K_{m,m,1}` for `m ≡ 2 (mod 4)`, `m ≥ 6`, with no slack. -/
theorem good_one_two {m : ℕ} (hm : m % 4 = 2) (h6 : 6 ≤ m) : Good m m 1 0 := by
  have : NeZero m := ⟨by omega⟩
  rcases Nat.lt_or_ge m 46 with h | h
  · obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 2 := ⟨m / 4, by omega⟩
    obtain ⟨h1, h2⟩ : 1 ≤ j ∧ j ≤ 10 := by omega
    interval_cases j
    · exact good_6_6_1
    · exact (good_oneE (T := tM10) (m := 10) (by unfold FitsE; decide) tM10_one).1 tM10_dia
    · exact (good_oneE (T := tM14) (m := 14) (by unfold FitsE; decide) tM14_one).1 tM14_dia
    · exact (good_oneE (T := tM18) (m := 18) (by unfold FitsE; decide) tM18_one).1 tM18_dia
    · exact (good_oneE (T := tM22) (m := 22) (by unfold FitsE; decide) tM22_one).1 tM22_dia
    · exact (good_oneE (T := tM26) (m := 26) (by unfold FitsE; decide) tM26_one).1 tM26_dia
    · exact (good_oneE (T := tM30) (m := 30) (by unfold FitsE; decide) tM30_one).1 tM30_dia
    · exact (good_oneE (T := tM34) (m := 34) (by unfold FitsE; decide) tM34_one).1 tM34_dia
    · exact (good_oneE (T := tM38) (m := 38) (by unfold FitsE; decide) tM38_one).1 tM38_dia
    · exact (good_oneE (T := tM42) (m := 42) (by unfold FitsE; decide) tM42_one).1 tM42_dia
  · exact (good_largeE (T := tM) (m := m) ⟨by show 7 + 3 ≤ m; omega, by show (m + 1 + 3 * 7) % 4 = 0; omega⟩
      tM_all (by show m % 4 = 10 % 4; omega) (by show 10 + 36 ≤ m; omega)).1 tM_dia

/-- `K_{m+2,m,1}` for `4 ∣ m`, `m ≥ 4`, with no slack. -/
theorem good_one_four {m : ℕ} (hm : m % 4 = 0) (h4 : 4 ≤ m) : Good (m + 2) m 1 0 := by
  have : NeZero m := ⟨by omega⟩
  rcases Nat.lt_or_ge m 52 with h | h
  · obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j := ⟨m / 4, by omega⟩
    obtain ⟨h1, h2⟩ : 1 ≤ j ∧ j ≤ 12 := by omega
    interval_cases j
    · exact good_6_4_1
    · exact good_10_8_1
    · exact (good_oneE (T := tN12) (m := 12) (by unfold FitsE; decide) tN12_one).2
        tN12_cov tN12_op tN12_oe (by decide) (by decide)
    · exact (good_oneE (T := tN16) (m := 16) (by unfold FitsE; decide) tN16_one).2
        tN16_cov tN16_op tN16_oe (by decide) (by decide)
    · exact (good_oneE (T := tN20) (m := 20) (by unfold FitsE; decide) tN20_one).2
        tN20_cov tN20_op tN20_oe (by decide) (by decide)
    · exact (good_oneE (T := tN24) (m := 24) (by unfold FitsE; decide) tN24_one).2
        tN24_cov tN24_op tN24_oe (by decide) (by decide)
    · exact (good_oneE (T := tN28) (m := 28) (by unfold FitsE; decide) tN28_one).2
        tN28_cov tN28_op tN28_oe (by decide) (by decide)
    · exact (good_oneE (T := tN32) (m := 32) (by unfold FitsE; decide) tN32_one).2
        tN32_cov tN32_op tN32_oe (by decide) (by decide)
    · exact (good_oneE (T := tN36) (m := 36) (by unfold FitsE; decide) tN36_one).2
        tN36_cov tN36_op tN36_oe (by decide) (by decide)
    · exact (good_oneE (T := tN40) (m := 40) (by unfold FitsE; decide) tN40_one).2
        tN40_cov tN40_op tN40_oe (by decide) (by decide)
    · exact (good_oneE (T := tN44) (m := 44) (by unfold FitsE; decide) tN44_one).2
        tN44_cov tN44_op tN44_oe (by decide) (by decide)
    · exact (good_oneE (T := tN48) (m := 48) (by unfold FitsE; decide) tN48_one).2
        tN48_cov tN48_op tN48_oe (by decide) (by decide)
  · exact (good_largeE (T := tN) (m := m) ⟨by show 9 + 3 ≤ m; omega, by show (m + 1 + 3 * 9) % 4 = 0; omega⟩
      tN_all (by show m % 4 = 16 % 4; omega) (by show 16 + 36 ≤ m; omega)).2 tN_cov tN_op tN_oe
      (by decide) (by show (m + 1) % 4 = (3 + 2) % 4; omega)

/-- White's value for `n = 1`, `m ≥ 4` even and `l ≡ 2 (mod 4)`. -/
theorem isMin_n1_rest (l m : ℕ) (hm4 : 4 ≤ m) (hm : m % 2 = 0) (hml : m ≤ l) (hl : l % 4 = 2) :
    ∃ R : Rot l m 1, IsMin R := by
  rcases Nat.lt_or_ge 0 (m % 4) with h | h
  · exact (good_one_two (m := m) (by omega) (by omega)).isMin_from (by norm_num) (by omega) le_rfl
      (by omega) (by omega) (by omega) l hml
  · exact (good_one_four (m := m) (by omega) hm4).isMin_from (by norm_num) (by omega) (by omega)
      (by omega) (by omega) (by omega) l (by omega)

end WhiteGenus
