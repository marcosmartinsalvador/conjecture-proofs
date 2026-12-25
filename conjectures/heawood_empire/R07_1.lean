import conjectures.heawood_empire.Best

/-! # Tables for `n = 12 t + 7` -/

set_option maxRecDepth 100000
namespace HeawoodEmpire
open Head

def t7_1 : Tab where
  H := { r := 7, C0 := 0, U0 := 1, d0 := 2, lo := true, Na := -1, k := 4, cur := [(2, 1), (5, 3), (5, 3), (3, 2), (-3, -1), (0, -1), (0, 1), (4, 2), (-4, -3), (3, 1), (4, 2), (5, 4)], gl := [12, 2, 1, 13, 9, 6, 5, 10, 14, 4, 7, 15], twl := [true, true, true, false, false, false, false, true, true, false, true, true], loo := [0, 3, 8, 11], hc := 2, kap := [0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1], par := [0, 2, 0, 0, 0, 9, 3, 10, 0, 0, 4, 8, 0, 6, 1, 4], rk := [0, 2, 1, 2, 0, 3, 3, 2, 4, 2, 1, 5, 1, 4, 3, 1], roots := [0, 4], pot := [(-2, -1), (-2, -1), (-4, -3), (-11, -6)], ent := [0, 3, 8, 11], ht := [1, 1, 1, 1], cmb := [(4, -1, -4)], cmn := (1, 3) }
  D := []
  fs := []
  bk := []
  sg := [true, false, true, true]
  bad := 1
theorem t7_1_ok : t7_1.Ok := by decide +kernel
theorem gt7_1 {t m : ℕ} (c : Cov 2 (-1) t m) : Best m (12 * t + 7) := 
  Tab.good t7_1_ok c rfl rfl rfl

def t7_2 : Tab where
  H := { r := 7, C0 := 0, U0 := 1, d0 := 2, lo := true, Na := -1, k := 4, cur := [(2, 1), (5, 3), (5, 3), (3, 2), (0, -1), (-3, -1), (0, 1), (4, 2), (-4, -3), (3, 1), (5, 4), (4, 2)], gl := [12, 2, 1, 13, 6, 9, 4, 11, 14, 5, 15, 7], twl := [true, true, true, false, false, false, false, true, true, false, true, true], loo := [0, 3, 8, 10], hc := 3, kap := [0, 0, 0, 0, 1, 2, 2, 1, 0, 0, 2, 1, 0, 2, 0, 1], par := [0, 2, 0, 0, 0, 0, 5, 4, 0, 3, 5, 0, 0, 6, 1, 4], rk := [0, 2, 1, 2, 0, 0, 1, 1, 4, 3, 1, 2, 1, 2, 3, 1], roots := [0, 4, 5], pot := [(-2, -1), (-2, -1), (-4, -3), (-7, -4)], ent := [0, 3, 8, 10], ht := [1, 1, 1, 1], cmb := [(6, -12, 0)], cmn := (-5, 0) }
  D := []
  fs := []
  bk := []
  sg := [true, false, true, true]
  bad := 1
theorem t7_2_ok : t7_2.Ok := by decide +kernel
theorem gt7_2 {t m : ℕ} (c : Cov 3 (-1) t m) : Best m (12 * t + 7) := 
  Tab.good t7_2_ok c rfl rfl rfl

end HeawoodEmpire
