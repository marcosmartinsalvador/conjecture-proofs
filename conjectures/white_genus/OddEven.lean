import conjectures.white_genus.TabGood
import conjectures.white_genus.TablesA
import conjectures.white_genus.TablesB
import conjectures.white_genus.TablesC
import conjectures.white_genus.TablesD
import conjectures.white_genus.TablesK
import conjectures.white_genus.TablesL
import conjectures.white_genus.SeedsEven
import conjectures.white_genus.SeedsBig19
import conjectures.white_genus.SeedsBig23

/-!
# Odd middle part, even smallest part (PROOF.md, sections 9 to 11)

White's value for `l ≥ m ≥ n ≥ 2` with `m` odd and `n` even. The starting maps come from the
tables of `TablesA.lean`, …, `TablesL.lean` (not the ones of the written proof; they were found by
computer), from the thirteen explicit maps of `SeedsEven.lean` and, for `m = 19` and `m = 23`, from
the nine of `SeedsBig19.lean` and `SeedsBig23.lean`. With `s = m + n`:

| `m, n` mod 4 | defects of the starting maps                        |
|--------------|-----------------------------------------------------|
| 1, 2         | 1 for `l = m`, 0 for `l = m + 1`                    |
| 1, 0         | 3 for `l = m`, 0 for `l = m + 1`                    |
| 3, 2         | 1 for `l = m`, 0 for `l = m + 3`                    |
| 3, 0         | 3, 2, 1, 0 for `l = m`, `m + 1`, `m + 2`, `m + 3`   |

All other `l` follow with the diamond sum.
-/

namespace WhiteGenus

variable {m n : ℕ}

private theorem seed_good {l m n F : ℕ} (R : Rot l m n) (h : R.faces = F) (d : ℕ)
    (hd : l * (m + n) + 2 * (m * n) ≤ 2 * F + d) : Good l m n d := ⟨R, by rw [h]; exact hd⟩

theorem good_A (hm : m % 4 = 1) (hn : n % 4 = 2) (hnm : n ≤ m) (h6 : 6 ≤ n) :
    Good m m n 1 ∧ Good (m + 1) m n 0 := by
  have H : Fits 6 3 m n := by unfold Fits; omega
  have hs : (m + n) % 4 = (1 + 2) % 4 := by omega
  rcases Nat.lt_or_ge m 49 with h | h
  · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        m = 9 ∨ m = 13 ∨ m = 17 ∨ m = 21 ∨ m = 25 ∨ m = 29 ∨ m = 33 ∨ m = 37 ∨ m = 41 ∨ m = 45 := by omega
    · exact ⟨good_one 1 1 rfl rfl H (by norm_num) tA9_one tA9_op (by norm_num) hs 0 (by norm_num) tA9_dia,
        good_one 1 1 rfl rfl H (by norm_num) tA9_one tA9_op (by norm_num) hs 1 le_rfl tA9_dia⟩
    · exact ⟨good_one 1 1 rfl rfl H (by norm_num) tA13_one tA13_op (by norm_num) hs 0 (by norm_num) tA13_dia,
        good_one 1 1 rfl rfl H (by norm_num) tA13_one tA13_op (by norm_num) hs 1 le_rfl tA13_dia⟩
    · exact ⟨good_one 1 1 rfl rfl H (by norm_num) tA17_one tA17_op (by norm_num) hs 0 (by norm_num) tA17_dia,
        good_one 1 1 rfl rfl H (by norm_num) tA17_one tA17_op (by norm_num) hs 1 le_rfl tA17_dia⟩
    · exact ⟨good_one 1 1 rfl rfl H (by norm_num) tA21_one tA21_op (by norm_num) hs 0 (by norm_num) tA21_dia,
        good_one 1 1 rfl rfl H (by norm_num) tA21_one tA21_op (by norm_num) hs 1 le_rfl tA21_dia⟩
    · exact ⟨good_one 1 1 rfl rfl H (by norm_num) tA25_one tA25_op (by norm_num) hs 0 (by norm_num) tA25_dia,
        good_one 1 1 rfl rfl H (by norm_num) tA25_one tA25_op (by norm_num) hs 1 le_rfl tA25_dia⟩
    · exact ⟨good_one 1 1 rfl rfl H (by norm_num) tA29_one tA29_op (by norm_num) hs 0 (by norm_num) tA29_dia,
        good_one 1 1 rfl rfl H (by norm_num) tA29_one tA29_op (by norm_num) hs 1 le_rfl tA29_dia⟩
    · exact ⟨good_one 1 1 rfl rfl H (by norm_num) tA33_one tA33_op (by norm_num) hs 0 (by norm_num) tA33_dia,
        good_one 1 1 rfl rfl H (by norm_num) tA33_one tA33_op (by norm_num) hs 1 le_rfl tA33_dia⟩
    · exact ⟨good_one 1 1 rfl rfl H (by norm_num) tA37_one tA37_op (by norm_num) hs 0 (by norm_num) tA37_dia,
        good_one 1 1 rfl rfl H (by norm_num) tA37_one tA37_op (by norm_num) hs 1 le_rfl tA37_dia⟩
    · exact ⟨good_one 1 1 rfl rfl H (by norm_num) tA41_one tA41_op (by norm_num) hs 0 (by norm_num) tA41_dia,
        good_one 1 1 rfl rfl H (by norm_num) tA41_one tA41_op (by norm_num) hs 1 le_rfl tA41_dia⟩
    · exact ⟨good_one 1 1 rfl rfl H (by norm_num) tA45_one tA45_op (by norm_num) hs 0 (by norm_num) tA45_dia,
        good_one 1 1 rfl rfl H (by norm_num) tA45_one tA45_op (by norm_num) hs 1 le_rfl tA45_dia⟩
  · have hN : m % 4 = tA.N % 4 := hm
    exact ⟨good_large 1 1 rfl rfl H tA_all tA_op hN h (by norm_num) hs 0 (by norm_num) tA_dia,
      good_large 1 1 rfl rfl H tA_all tA_op hN h (by norm_num) hs 1 le_rfl tA_dia⟩

theorem good_A2 (hm : m % 4 = 1) (hn : n = 2) (h9 : 9 ≤ m) :
    Good m m n 1 ∧ Good (m + 1) m n 0 := by
  have H : Fits 8 1 m n := by unfold Fits; omega
  have hs : (m + n) % 4 = (1 + 2) % 4 := by omega
  rcases Nat.lt_or_ge m 49 with h | h
  · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        m = 9 ∨ m = 13 ∨ m = 17 ∨ m = 21 ∨ m = 25 ∨ m = 29 ∨ m = 33 ∨ m = 37 ∨ m = 41 ∨ m = 45 := by omega
    · exact ⟨good_one 1 1 rfl rfl H (by norm_num) tE9_one tE9_op (by norm_num) hs 0 (by norm_num) tE9_dia,
        good_one 1 1 rfl rfl H (by norm_num) tE9_one tE9_op (by norm_num) hs 1 le_rfl tE9_dia⟩
    · exact ⟨good_one 1 1 rfl rfl H (by norm_num) tE13_one tE13_op (by norm_num) hs 0 (by norm_num) tE13_dia,
        good_one 1 1 rfl rfl H (by norm_num) tE13_one tE13_op (by norm_num) hs 1 le_rfl tE13_dia⟩
    · exact ⟨good_one 1 1 rfl rfl H (by norm_num) tE17_one tE17_op (by norm_num) hs 0 (by norm_num) tE17_dia,
        good_one 1 1 rfl rfl H (by norm_num) tE17_one tE17_op (by norm_num) hs 1 le_rfl tE17_dia⟩
    · exact ⟨good_one 1 1 rfl rfl H (by norm_num) tE21_one tE21_op (by norm_num) hs 0 (by norm_num) tE21_dia,
        good_one 1 1 rfl rfl H (by norm_num) tE21_one tE21_op (by norm_num) hs 1 le_rfl tE21_dia⟩
    · exact ⟨good_one 1 1 rfl rfl H (by norm_num) tE25_one tE25_op (by norm_num) hs 0 (by norm_num) tE25_dia,
        good_one 1 1 rfl rfl H (by norm_num) tE25_one tE25_op (by norm_num) hs 1 le_rfl tE25_dia⟩
    · exact ⟨good_one 1 1 rfl rfl H (by norm_num) tE29_one tE29_op (by norm_num) hs 0 (by norm_num) tE29_dia,
        good_one 1 1 rfl rfl H (by norm_num) tE29_one tE29_op (by norm_num) hs 1 le_rfl tE29_dia⟩
    · exact ⟨good_one 1 1 rfl rfl H (by norm_num) tE33_one tE33_op (by norm_num) hs 0 (by norm_num) tE33_dia,
        good_one 1 1 rfl rfl H (by norm_num) tE33_one tE33_op (by norm_num) hs 1 le_rfl tE33_dia⟩
    · exact ⟨good_one 1 1 rfl rfl H (by norm_num) tE37_one tE37_op (by norm_num) hs 0 (by norm_num) tE37_dia,
        good_one 1 1 rfl rfl H (by norm_num) tE37_one tE37_op (by norm_num) hs 1 le_rfl tE37_dia⟩
    · exact ⟨good_one 1 1 rfl rfl H (by norm_num) tE41_one tE41_op (by norm_num) hs 0 (by norm_num) tE41_dia,
        good_one 1 1 rfl rfl H (by norm_num) tE41_one tE41_op (by norm_num) hs 1 le_rfl tE41_dia⟩
    · exact ⟨good_one 1 1 rfl rfl H (by norm_num) tE45_one tE45_op (by norm_num) hs 0 (by norm_num) tE45_dia,
        good_one 1 1 rfl rfl H (by norm_num) tE45_one tE45_op (by norm_num) hs 1 le_rfl tE45_dia⟩
  · have hN : m % 4 = tE.N % 4 := hm
    exact ⟨good_large 1 1 rfl rfl H tE_all tE_op hN h (by norm_num) hs 0 (by norm_num) tE_dia,
      good_large 1 1 rfl rfl H tE_all tE_op hN h (by norm_num) hs 1 le_rfl tE_dia⟩

theorem good_B4 (hm : m % 4 = 1) (hn : n = 4) (h9 : 9 ≤ m) :
    Good m m n 3 ∧ Good (m + 1) m n 0 := by
  have H : Fits 8 3 m n := by unfold Fits; omega
  have hs : (m + n) % 4 = (3 + 2) % 4 := by omega
  rcases Nat.lt_or_ge m 53 with h | h
  · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        m = 9 ∨ m = 13 ∨ m = 17 ∨ m = 21 ∨ m = 25 ∨ m = 29 ∨ m = 33 ∨ m = 37 ∨ m = 41 ∨ m = 45 ∨ m = 49 := by omega
    · exact ⟨good_one 3 1 rfl rfl H (by norm_num) tG9_one tG9_op (by norm_num) hs 0 (by norm_num) tG9_dia,
        good_one 3 1 rfl rfl H (by norm_num) tG9_one tG9_op (by norm_num) hs 1 le_rfl tG9_dia⟩
    · exact ⟨good_one 3 1 rfl rfl H (by norm_num) tG13_one tG13_op (by norm_num) hs 0 (by norm_num) tG13_dia,
        good_one 3 1 rfl rfl H (by norm_num) tG13_one tG13_op (by norm_num) hs 1 le_rfl tG13_dia⟩
    · exact ⟨good_one 3 1 rfl rfl H (by norm_num) tG17_one tG17_op (by norm_num) hs 0 (by norm_num) tG17_dia,
        good_one 3 1 rfl rfl H (by norm_num) tG17_one tG17_op (by norm_num) hs 1 le_rfl tG17_dia⟩
    · exact ⟨good_one 3 1 rfl rfl H (by norm_num) tG21_one tG21_op (by norm_num) hs 0 (by norm_num) tG21_dia,
        good_one 3 1 rfl rfl H (by norm_num) tG21_one tG21_op (by norm_num) hs 1 le_rfl tG21_dia⟩
    · exact ⟨good_one 3 1 rfl rfl H (by norm_num) tG25_one tG25_op (by norm_num) hs 0 (by norm_num) tG25_dia,
        good_one 3 1 rfl rfl H (by norm_num) tG25_one tG25_op (by norm_num) hs 1 le_rfl tG25_dia⟩
    · exact ⟨good_one 3 1 rfl rfl H (by norm_num) tG29_one tG29_op (by norm_num) hs 0 (by norm_num) tG29_dia,
        good_one 3 1 rfl rfl H (by norm_num) tG29_one tG29_op (by norm_num) hs 1 le_rfl tG29_dia⟩
    · exact ⟨good_one 3 1 rfl rfl H (by norm_num) tG33_one tG33_op (by norm_num) hs 0 (by norm_num) tG33_dia,
        good_one 3 1 rfl rfl H (by norm_num) tG33_one tG33_op (by norm_num) hs 1 le_rfl tG33_dia⟩
    · exact ⟨good_one 3 1 rfl rfl H (by norm_num) tG37_one tG37_op (by norm_num) hs 0 (by norm_num) tG37_dia,
        good_one 3 1 rfl rfl H (by norm_num) tG37_one tG37_op (by norm_num) hs 1 le_rfl tG37_dia⟩
    · exact ⟨good_one 3 1 rfl rfl H (by norm_num) tG41_one tG41_op (by norm_num) hs 0 (by norm_num) tG41_dia,
        good_one 3 1 rfl rfl H (by norm_num) tG41_one tG41_op (by norm_num) hs 1 le_rfl tG41_dia⟩
    · exact ⟨good_one 3 1 rfl rfl H (by norm_num) tG45_one tG45_op (by norm_num) hs 0 (by norm_num) tG45_dia,
        good_one 3 1 rfl rfl H (by norm_num) tG45_one tG45_op (by norm_num) hs 1 le_rfl tG45_dia⟩
    · exact ⟨good_one 3 1 rfl rfl H (by norm_num) tG49_one tG49_op (by norm_num) hs 0 (by norm_num) tG49_dia,
        good_one 3 1 rfl rfl H (by norm_num) tG49_one tG49_op (by norm_num) hs 1 le_rfl tG49_dia⟩
  · have hN : m % 4 = tG.N % 4 := hm
    exact ⟨good_large 3 1 rfl rfl H tG_all tG_op hN h (by norm_num) hs 0 (by norm_num) tG_dia,
      good_large 3 1 rfl rfl H tG_all tG_op hN h (by norm_num) hs 1 le_rfl tG_dia⟩

theorem good_B (hm : m % 4 = 1) (hn : n % 4 = 0) (hnm : n ≤ m) (h8 : 8 ≤ n) :
    Good m m n 3 := by
  have H : Fits 6 5 m n := by unfold Fits; omega
  rcases Nat.lt_or_ge m 49 with h | h
  · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        m = 9 ∨ m = 13 ∨ m = 17 ∨ m = 21 ∨ m = 25 ∨ m = 29 ∨ m = 33 ∨ m = 37 ∨ m = 41 ∨ m = 45 := by omega
    · exact good_one0 3 1 rfl rfl H (by norm_num) tB9_one tB9_dia
    · exact good_one0 3 1 rfl rfl H (by norm_num) tB13_one tB13_dia
    · exact good_one0 3 1 rfl rfl H (by norm_num) tB17_one tB17_dia
    · exact good_one0 3 1 rfl rfl H (by norm_num) tB21_one tB21_dia
    · exact good_one0 3 1 rfl rfl H (by norm_num) tB25_one tB25_dia
    · exact good_one0 3 1 rfl rfl H (by norm_num) tB29_one tB29_dia
    · exact good_one0 3 1 rfl rfl H (by norm_num) tB33_one tB33_dia
    · exact good_one0 3 1 rfl rfl H (by norm_num) tB37_one tB37_dia
    · exact good_one0 3 1 rfl rfl H (by norm_num) tB41_one tB41_dia
    · exact good_one0 3 1 rfl rfl H (by norm_num) tB45_one tB45_dia
  · exact good_large0 3 1 rfl rfl H tB_all tB_dia hm h

theorem good_B1 (hm : m % 4 = 1) (hn : n % 4 = 0) (hnm : n ≤ m) (h8 : 8 ≤ n) :
    Good (m + 1) m n 0 := by
  have H : Fits 6 5 m n := by unfold Fits; omega
  have hs : (m + n) % 4 = (3 + 2) % 4 := by omega
  rcases Nat.lt_or_ge m 53 with h | h
  · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        m = 9 ∨ m = 13 ∨ m = 17 ∨ m = 21 ∨ m = 25 ∨ m = 29 ∨ m = 33 ∨ m = 37 ∨ m = 41 ∨ m = 45 ∨ m = 49 := by omega
    · exact good_oneC 3 1 rfl rfl H (by norm_num) tH9_one tH9_op (by norm_num) hs tH9_cov
    · exact good_oneC 3 1 rfl rfl H (by norm_num) tH13_one tH13_op (by norm_num) hs tH13_cov
    · exact good_oneC 3 1 rfl rfl H (by norm_num) tH17_one tH17_op (by norm_num) hs tH17_cov
    · exact good_oneC 3 1 rfl rfl H (by norm_num) tH21_one tH21_op (by norm_num) hs tH21_cov
    · exact good_oneC 3 1 rfl rfl H (by norm_num) tH25_one tH25_op (by norm_num) hs tH25_cov
    · exact good_oneC 3 1 rfl rfl H (by norm_num) tH29_one tH29_op (by norm_num) hs tH29_cov
    · exact good_oneC 3 1 rfl rfl H (by norm_num) tH33_one tH33_op (by norm_num) hs tH33_cov
    · exact good_oneC 3 1 rfl rfl H (by norm_num) tH37_one tH37_op (by norm_num) hs tH37_cov
    · exact good_oneC 3 1 rfl rfl H (by norm_num) tH41_one tH41_op (by norm_num) hs tH41_cov
    · exact good_oneC 3 1 rfl rfl H (by norm_num) tH45_one tH45_op (by norm_num) hs tH45_cov
    · exact good_oneC 3 1 rfl rfl H (by norm_num) tH49_one tH49_op (by norm_num) hs tH49_cov
  · exact good_largeC 3 1 rfl rfl H tH_all tH_op hm h (by norm_num) hs tH_cov

theorem good_C (hm : m % 4 = 3) (hn : n % 4 = 2) (hnm : n ≤ m) (h6 : 6 ≤ n) :
    Good m m n 1 := by
  have H : Fits 6 5 m n := by unfold Fits; omega
  rcases Nat.lt_or_ge m 51 with h | h
  · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        m = 7 ∨ m = 11 ∨ m = 15 ∨ m = 19 ∨ m = 23 ∨ m = 27 ∨ m = 31 ∨ m = 35 ∨ m = 39 ∨ m = 43 ∨ m = 47 := by omega
    · exact good_one0 1 1 rfl rfl H (by norm_num) tC7_one tC7_dia
    · exact good_one0 1 1 rfl rfl H (by norm_num) tC11_one tC11_dia
    · exact good_one0 1 1 rfl rfl H (by norm_num) tC15_one tC15_dia
    · exact good_one0 1 1 rfl rfl H (by norm_num) tC19_one tC19_dia
    · exact good_one0 1 1 rfl rfl H (by norm_num) tC23_one tC23_dia
    · exact good_one0 1 1 rfl rfl H (by norm_num) tC27_one tC27_dia
    · exact good_one0 1 1 rfl rfl H (by norm_num) tC31_one tC31_dia
    · exact good_one0 1 1 rfl rfl H (by norm_num) tC35_one tC35_dia
    · exact good_one0 1 1 rfl rfl H (by norm_num) tC39_one tC39_dia
    · exact good_one0 1 1 rfl rfl H (by norm_num) tC43_one tC43_dia
    · exact good_one0 1 1 rfl rfl H (by norm_num) tC47_one tC47_dia
  · exact good_large0 1 1 rfl rfl H tC_all tC_dia hm h

theorem good_C2 (hm : m % 4 = 3) (hn : n = 2) (h11 : 11 ≤ m) :
    Good m m n 1 := by
  have H : Fits 10 1 m n := by unfold Fits; omega
  rcases Nat.lt_or_ge m 55 with h | h
  · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        m = 11 ∨ m = 15 ∨ m = 19 ∨ m = 23 ∨ m = 27 ∨ m = 31 ∨ m = 35 ∨ m = 39 ∨ m = 43 ∨ m = 47 ∨ m = 51 := by omega
    · exact good_one0 1 1 rfl rfl H (by norm_num) tI11_one tI11_dia
    · exact good_one0 1 1 rfl rfl H (by norm_num) tI15_one tI15_dia
    · exact good_one0 1 1 rfl rfl H (by norm_num) tI19_one tI19_dia
    · exact good_one0 1 1 rfl rfl H (by norm_num) tI23_one tI23_dia
    · exact good_one0 1 1 rfl rfl H (by norm_num) tI27_one tI27_dia
    · exact good_one0 1 1 rfl rfl H (by norm_num) tI31_one tI31_dia
    · exact good_one0 1 1 rfl rfl H (by norm_num) tI35_one tI35_dia
    · exact good_one0 1 1 rfl rfl H (by norm_num) tI39_one tI39_dia
    · exact good_one0 1 1 rfl rfl H (by norm_num) tI43_one tI43_dia
    · exact good_one0 1 1 rfl rfl H (by norm_num) tI47_one tI47_dia
    · exact good_one0 1 1 rfl rfl H (by norm_num) tI51_one tI51_dia
  · exact good_large0 1 1 rfl rfl H tI_all tI_dia hm h

theorem good_D (hm : m % 4 = 3) (hn : n % 4 = 0) (hnm : n ≤ m) (h4 : 4 ≤ n) (h11 : 11 ≤ m) :
    Good m m n 3 ∧ Good (m + 1) m n 2 ∧ Good (m + 2) m n 1 ∧ Good (m + 3) m n 0 := by
  have H : Fits 6 3 m n := by unfold Fits; omega
  have hs : (m + n) % 4 = (1 + 2) % 4 := by omega
  rcases Nat.lt_or_ge m 47 with h | h
  · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        m = 11 ∨ m = 15 ∨ m = 19 ∨ m = 23 ∨ m = 27 ∨ m = 31 ∨ m = 35 ∨ m = 39 ∨ m = 43 := by omega
    · exact ⟨good_one 1 3 rfl rfl H (by norm_num) tD11_one tD11_op (by norm_num) hs 0 (by norm_num) tD11_dia,
        good_one 1 3 rfl rfl H (by norm_num) tD11_one tD11_op (by norm_num) hs 1 (by norm_num) tD11_dia,
        good_one 1 3 rfl rfl H (by norm_num) tD11_one tD11_op (by norm_num) hs 2 (by norm_num) tD11_dia,
        good_one 1 3 rfl rfl H (by norm_num) tD11_one tD11_op (by norm_num) hs 3 (by norm_num) tD11_dia⟩
    · exact ⟨good_one 1 3 rfl rfl H (by norm_num) tD15_one tD15_op (by norm_num) hs 0 (by norm_num) tD15_dia,
        good_one 1 3 rfl rfl H (by norm_num) tD15_one tD15_op (by norm_num) hs 1 (by norm_num) tD15_dia,
        good_one 1 3 rfl rfl H (by norm_num) tD15_one tD15_op (by norm_num) hs 2 (by norm_num) tD15_dia,
        good_one 1 3 rfl rfl H (by norm_num) tD15_one tD15_op (by norm_num) hs 3 (by norm_num) tD15_dia⟩
    · exact ⟨good_one 1 3 rfl rfl H (by norm_num) tD19_one tD19_op (by norm_num) hs 0 (by norm_num) tD19_dia,
        good_one 1 3 rfl rfl H (by norm_num) tD19_one tD19_op (by norm_num) hs 1 (by norm_num) tD19_dia,
        good_one 1 3 rfl rfl H (by norm_num) tD19_one tD19_op (by norm_num) hs 2 (by norm_num) tD19_dia,
        good_one 1 3 rfl rfl H (by norm_num) tD19_one tD19_op (by norm_num) hs 3 (by norm_num) tD19_dia⟩
    · exact ⟨good_one 1 3 rfl rfl H (by norm_num) tD23_one tD23_op (by norm_num) hs 0 (by norm_num) tD23_dia,
        good_one 1 3 rfl rfl H (by norm_num) tD23_one tD23_op (by norm_num) hs 1 (by norm_num) tD23_dia,
        good_one 1 3 rfl rfl H (by norm_num) tD23_one tD23_op (by norm_num) hs 2 (by norm_num) tD23_dia,
        good_one 1 3 rfl rfl H (by norm_num) tD23_one tD23_op (by norm_num) hs 3 (by norm_num) tD23_dia⟩
    · exact ⟨good_one 1 3 rfl rfl H (by norm_num) tD27_one tD27_op (by norm_num) hs 0 (by norm_num) tD27_dia,
        good_one 1 3 rfl rfl H (by norm_num) tD27_one tD27_op (by norm_num) hs 1 (by norm_num) tD27_dia,
        good_one 1 3 rfl rfl H (by norm_num) tD27_one tD27_op (by norm_num) hs 2 (by norm_num) tD27_dia,
        good_one 1 3 rfl rfl H (by norm_num) tD27_one tD27_op (by norm_num) hs 3 (by norm_num) tD27_dia⟩
    · exact ⟨good_one 1 3 rfl rfl H (by norm_num) tD31_one tD31_op (by norm_num) hs 0 (by norm_num) tD31_dia,
        good_one 1 3 rfl rfl H (by norm_num) tD31_one tD31_op (by norm_num) hs 1 (by norm_num) tD31_dia,
        good_one 1 3 rfl rfl H (by norm_num) tD31_one tD31_op (by norm_num) hs 2 (by norm_num) tD31_dia,
        good_one 1 3 rfl rfl H (by norm_num) tD31_one tD31_op (by norm_num) hs 3 (by norm_num) tD31_dia⟩
    · exact ⟨good_one 1 3 rfl rfl H (by norm_num) tD35_one tD35_op (by norm_num) hs 0 (by norm_num) tD35_dia,
        good_one 1 3 rfl rfl H (by norm_num) tD35_one tD35_op (by norm_num) hs 1 (by norm_num) tD35_dia,
        good_one 1 3 rfl rfl H (by norm_num) tD35_one tD35_op (by norm_num) hs 2 (by norm_num) tD35_dia,
        good_one 1 3 rfl rfl H (by norm_num) tD35_one tD35_op (by norm_num) hs 3 (by norm_num) tD35_dia⟩
    · exact ⟨good_one 1 3 rfl rfl H (by norm_num) tD39_one tD39_op (by norm_num) hs 0 (by norm_num) tD39_dia,
        good_one 1 3 rfl rfl H (by norm_num) tD39_one tD39_op (by norm_num) hs 1 (by norm_num) tD39_dia,
        good_one 1 3 rfl rfl H (by norm_num) tD39_one tD39_op (by norm_num) hs 2 (by norm_num) tD39_dia,
        good_one 1 3 rfl rfl H (by norm_num) tD39_one tD39_op (by norm_num) hs 3 (by norm_num) tD39_dia⟩
    · exact ⟨good_one 1 3 rfl rfl H (by norm_num) tD43_one tD43_op (by norm_num) hs 0 (by norm_num) tD43_dia,
        good_one 1 3 rfl rfl H (by norm_num) tD43_one tD43_op (by norm_num) hs 1 (by norm_num) tD43_dia,
        good_one 1 3 rfl rfl H (by norm_num) tD43_one tD43_op (by norm_num) hs 2 (by norm_num) tD43_dia,
        good_one 1 3 rfl rfl H (by norm_num) tD43_one tD43_op (by norm_num) hs 3 (by norm_num) tD43_dia⟩
  · have hN : m % 4 = tD.N % 4 := hm
    exact ⟨good_large 1 3 rfl rfl H tD_all tD_op hN h (by norm_num) hs 0 (by norm_num) tD_dia,
      good_large 1 3 rfl rfl H tD_all tD_op hN h (by norm_num) hs 1 (by norm_num) tD_dia,
      good_large 1 3 rfl rfl H tD_all tD_op hN h (by norm_num) hs 2 (by norm_num) tD_dia,
      good_large 1 3 rfl rfl H tD_all tD_op hN h (by norm_num) hs 3 (by norm_num) tD_dia⟩

theorem good_K0 (hm : m % 4 = 3) (hn : n % 4 = 2) (hnm : n ≤ m) (h6 : 6 ≤ n) (h11 : 11 ≤ m)
    (h19 : m ≠ 19) (h23 : m ≠ 23) :
    Good (m + 3) m n 0 := by
  have H : Fits 6 5 m n := by unfold Fits; omega
  have hs : (m + n) % 4 = (3 + 2) % 4 := by omega
  rcases Nat.lt_or_ge m 71 with h | h
  · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        m = 11 ∨ m = 15 ∨ m = 27 ∨ m = 31 ∨ m = 35 ∨ m = 39 ∨ m = 43 ∨ m = 47 ∨ m = 51 ∨ m = 55 ∨ m = 59 ∨ m = 63 ∨ m = 67 := by omega
    · exact good_oneC 3 3 rfl rfl H (by norm_num) tK11_one tK11_op (by norm_num) hs tK11_cov
    · exact good_oneC 3 3 rfl rfl H (by norm_num) tK15_one tK15_op (by norm_num) hs tK15_cov
    · exact good_oneC 3 3 rfl rfl H (by norm_num) tK27_one tK27_op (by norm_num) hs tK27_cov
    · exact good_oneC 3 3 rfl rfl H (by norm_num) tK31_one tK31_op (by norm_num) hs tK31_cov
    · exact good_oneC 3 3 rfl rfl H (by norm_num) tK35_one tK35_op (by norm_num) hs tK35_cov
    · exact good_oneC 3 3 rfl rfl H (by norm_num) tK39_one tK39_op (by norm_num) hs tK39_cov
    · exact good_oneC 3 3 rfl rfl H (by norm_num) tK43_one tK43_op (by norm_num) hs tK43_cov
    · exact good_oneC 3 3 rfl rfl H (by norm_num) tK47_one tK47_op (by norm_num) hs tK47_cov
    · exact good_oneC 3 3 rfl rfl H (by norm_num) tK51_one tK51_op (by norm_num) hs tK51_cov
    · exact good_oneC 3 3 rfl rfl H (by norm_num) tK55_one tK55_op (by norm_num) hs tK55_cov
    · exact good_oneC 3 3 rfl rfl H (by norm_num) tK59_one tK59_op (by norm_num) hs tK59_cov
    · exact good_oneC 3 3 rfl rfl H (by norm_num) tK63_one tK63_op (by norm_num) hs tK63_cov
    · exact good_oneC 3 3 rfl rfl H (by norm_num) tK67_one tK67_op (by norm_num) hs tK67_cov
  · exact good_largeC 3 3 rfl rfl H tK_all tK_op hm h (by norm_num) hs tK_cov

theorem good_K (hm : m % 4 = 3) (hn : n % 4 = 2) (hnm : n ≤ m) (h6 : 6 ≤ n) (h11 : 11 ≤ m) :
    Good (m + 3) m n 0 := by
  rcases Nat.lt_trichotomy m 19 with h | rfl | h
  · exact good_K0 hm hn hnm h6 h11 (by omega) (by omega)
  · obtain rfl | rfl | rfl | rfl : n = 6 ∨ n = 10 ∨ n = 14 ∨ n = 18 := by omega
    · exact good_22_19_6
    · exact good_22_19_10
    · exact good_22_19_14
    · exact good_22_19_18
  · by_cases h23 : m = 23
    · subst h23
      obtain rfl | rfl | rfl | rfl | rfl : n = 6 ∨ n = 10 ∨ n = 14 ∨ n = 18 ∨ n = 22 := by omega
      · exact good_26_23_6
      · exact good_26_23_10
      · exact good_26_23_14
      · exact good_26_23_18
      · exact good_26_23_22
    · exact good_K0 hm hn hnm h6 h11 (by omega) h23

theorem good_L (hm : m % 4 = 3) (hn : n = 2) (h11 : 11 ≤ m) :
    Good (m + 3) m n 0 := by
  have H : Fits 10 1 m n := by unfold Fits; omega
  have hs : (m + n) % 4 = (3 + 2) % 4 := by omega
  rcases Nat.lt_or_ge m 71 with h | h
  · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        m = 11 ∨ m = 15 ∨ m = 19 ∨ m = 23 ∨ m = 27 ∨ m = 31 ∨ m = 35 ∨ m = 39 ∨ m = 43 ∨ m = 47 ∨ m = 51 ∨ m = 55 ∨ m = 59 ∨ m = 63 ∨ m = 67 := by omega
    · exact good_oneC 3 3 rfl rfl H (by norm_num) tL11_one tL11_op (by norm_num) hs tL11_cov
    · exact good_oneC 3 3 rfl rfl H (by norm_num) tL15_one tL15_op (by norm_num) hs tL15_cov
    · exact good_oneC 3 3 rfl rfl H (by norm_num) tL19_one tL19_op (by norm_num) hs tL19_cov
    · exact good_oneC 3 3 rfl rfl H (by norm_num) tL23_one tL23_op (by norm_num) hs tL23_cov
    · exact good_oneC 3 3 rfl rfl H (by norm_num) tL27_one tL27_op (by norm_num) hs tL27_cov
    · exact good_oneC 3 3 rfl rfl H (by norm_num) tL31_one tL31_op (by norm_num) hs tL31_cov
    · exact good_oneC 3 3 rfl rfl H (by norm_num) tL35_one tL35_op (by norm_num) hs tL35_cov
    · exact good_oneC 3 3 rfl rfl H (by norm_num) tL39_one tL39_op (by norm_num) hs tL39_cov
    · exact good_oneC 3 3 rfl rfl H (by norm_num) tL43_one tL43_op (by norm_num) hs tL43_cov
    · exact good_oneC 3 3 rfl rfl H (by norm_num) tL47_one tL47_op (by norm_num) hs tL47_cov
    · exact good_oneC 3 3 rfl rfl H (by norm_num) tL51_one tL51_op (by norm_num) hs tL51_cov
    · exact good_oneC 3 3 rfl rfl H (by norm_num) tL55_one tL55_op (by norm_num) hs tL55_cov
    · exact good_oneC 3 3 rfl rfl H (by norm_num) tL59_one tL59_op (by norm_num) hs tL59_cov
    · exact good_oneC 3 3 rfl rfl H (by norm_num) tL63_one tL63_op (by norm_num) hs tL63_cov
    · exact good_oneC 3 3 rfl rfl H (by norm_num) tL67_one tL67_op (by norm_num) hs tL67_cov
  · exact good_largeC 3 3 rfl rfl H tL_all tL_op hm h (by norm_num) hs tL_cov

private theorem from_tight {a d l : ℕ} (h : Good (m + a) m n 0) (hn : 1 ≤ n) (hnm : n ≤ m)
    (hm3 : 3 ≤ m) (h4 : (m + a - 2) % 4 = 0) (hl : m + a ≤ l) (_ : d = 0) :
    ∃ R : Rot l m n, IsMin R :=
  h.isMin_from hn hnm (by omega) (by omega) (by omega) h4 l hl

/-- White's value is reached for `l ≥ m ≥ n ≥ 2` with `m` odd and `n` even. -/
theorem isMin_odd_even (l m n : ℕ) (hn2 : 2 ≤ n) (hnm : n ≤ m) (hml : m ≤ l)
    (hm : m % 2 = 1) (hn : n % 2 = 0) : ∃ R : Rot l m n, IsMin R := by
  have h3 : 3 ≤ m := by omega
  rcases (by omega : m % 4 = 1 ∨ m % 4 = 3) with hm4 | hm4
  · -- `m = 1 mod 4`
    rcases (by omega : n % 4 = 2 ∨ n % 4 = 0) with hn4 | hn4
    · have key : Good m m n 1 ∧ Good (m + 1) m n 0 := by
        rcases Nat.lt_or_ge n 6 with h6 | h6
        · obtain rfl : n = 2 := by omega
          rcases Nat.lt_or_ge m 9 with h9 | h9
          · obtain rfl : m = 5 := by omega
            exact ⟨seed_good evR5_5_2 evR5_5_2_faces 1 (by norm_num),
              seed_good evR6_5_2 evR6_5_2_faces 0 (by norm_num)⟩
          · exact good_A2 hm4 rfl h9
        · exact good_A hm4 hn4 hnm h6
      rcases Nat.eq_or_lt_of_le hml with rfl | hlt
      · exact key.1.isMin (by omega) hnm le_rfl
          (by rw [dmin_val 3 1 (by omega) (by omega)])
      · exact from_tight (d := 0) key.2 (by omega) hnm h3 (by omega) hlt rfl
    · have key : Good m m n 3 ∧ Good (m + 1) m n 0 := by
        rcases Nat.lt_or_ge n 8 with h8 | h8
        · obtain rfl : n = 4 := by omega
          rcases Nat.lt_or_ge m 9 with h9 | h9
          · obtain rfl : m = 5 := by omega
            exact ⟨seed_good evR5_5_4 evR5_5_4_faces 3 (by norm_num),
              seed_good evR6_5_4 evR6_5_4_faces 0 (by norm_num)⟩
          · exact good_B4 hm4 rfl h9
        · exact ⟨good_B hm4 hn4 hnm h8, good_B1 hm4 hn4 hnm h8⟩
      rcases Nat.eq_or_lt_of_le hml with rfl | hlt
      · exact key.1.isMin (by omega) hnm le_rfl
          (by rw [dmin_val 3 3 (by omega) (by omega)])
      · exact from_tight (d := 0) key.2 (by omega) hnm h3 (by omega) hlt rfl
  · -- `m = 3 mod 4`
    rcases (by omega : n % 4 = 2 ∨ n % 4 = 0) with hn4 | hn4
    · have key : Good m m n 1 ∧ Good (m + 3) m n 0 := by
        rcases Nat.lt_or_ge n 6 with h6 | h6
        · obtain rfl : n = 2 := by omega
          rcases Nat.lt_or_ge m 11 with h9 | h9
          · obtain rfl | rfl : m = 3 ∨ m = 7 := by omega
            · exact ⟨seed_good evR3_3_2 evR3_3_2_faces 1 (by norm_num),
                seed_good evR6_3_2 evR6_3_2_faces 0 (by norm_num)⟩
            · exact ⟨seed_good evR7_7_2 evR7_7_2_faces 1 (by norm_num),
                seed_good evR10_7_2 evR10_7_2_faces 0 (by norm_num)⟩
          · exact ⟨good_C2 hm4 rfl h9, good_L hm4 rfl h9⟩
        · refine ⟨good_C hm4 hn4 hnm h6, ?_⟩
          rcases Nat.lt_or_ge m 11 with h9 | h9
          · obtain rfl : m = 7 := by omega
            obtain rfl : n = 6 := by omega
            exact seed_good evR10_7_6 evR10_7_6_faces 0 (by norm_num)
          · exact good_K hm4 hn4 hnm h6 h9
      rcases Nat.lt_or_ge l (m + 3) with hlt | hlt
      · obtain rfl | rfl | rfl : l = m ∨ l = m + 1 ∨ l = m + 2 := by omega
        · exact key.1.isMin (by omega) hnm le_rfl
            (by rw [dmin_val 1 3 (by omega) (by omega)])
        · obtain ⟨R, hR⟩ := key.1
          refine isMin_dsum (by omega) hnm le_rfl (by omega) (by omega) R 1 hR 1 le_rfl ?_
          rw [dmin_val (p := 1 + 2) 1 3 (by omega) (by omega),
            dmin_val (p := m + 1) 2 3 (by omega) (by omega)]
        · obtain ⟨R, hR⟩ := key.1
          refine isMin_dsum (by omega) hnm le_rfl (by omega) (by omega) R 1 hR 2 (by omega) ?_
          rw [dmin_val (p := 2 + 2) 2 3 (by omega) (by omega),
            dmin_val (p := m + 2) 3 3 (by omega) (by omega)]
      · exact from_tight (d := 0) key.2 (by omega) hnm h3 (by omega) hlt rfl
    · have key : Good m m n 3 ∧ Good (m + 1) m n 2 ∧ Good (m + 2) m n 1 ∧
          Good (m + 3) m n 0 := by
        rcases Nat.lt_or_ge m 11 with h9 | h9
        · obtain rfl : m = 7 := by omega
          obtain rfl : n = 4 := by omega
          exact ⟨seed_good evR7_7_4 evR7_7_4_faces 3 (by norm_num),
            seed_good evR8_7_4 evR8_7_4_faces 2 (by norm_num),
            seed_good evR9_7_4 evR9_7_4_faces 1 (by norm_num),
            seed_good evR10_7_4 evR10_7_4_faces 0 (by norm_num)⟩
        · exact good_D hm4 hn4 hnm (by omega) h9
      rcases Nat.lt_or_ge l (m + 3) with hlt | hlt
      · obtain rfl | rfl | rfl : l = m ∨ l = m + 1 ∨ l = m + 2 := by omega
        · exact key.1.isMin (by omega) hnm le_rfl
            (by rw [dmin_val 1 1 (by omega) (by omega)])
        · exact key.2.1.isMin (by omega) hnm (by omega)
            (by rw [dmin_val 2 1 (by omega) (by omega)])
        · exact key.2.2.1.isMin (by omega) hnm (by omega)
            (by rw [dmin_val 3 1 (by omega) (by omega)])
      · exact from_tight (d := 0) key.2.2.2 (by omega) hnm h3 (by omega) hlt rfl

end WhiteGenus
