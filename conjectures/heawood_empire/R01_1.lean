import conjectures.heawood_empire.Best

/-! # Tables for `n = 12 t + 1` -/

set_option maxRecDepth 100000
namespace HeawoodEmpire
open Head

def t1_1 : Tab where
  H := { r := 1, C0 := -2, U0 := -1, d0 := 0, lo := true, Na := -3, k := 6, cur := [(2, -1), (-2, 0), (0, 1), (2, -1), (-4, 0), (2, 1), (4, 1), (5, 0), (3, 0), (0, 1), (5, 0), (-5, -1), (2, 0), (4, 0), (-6, 0), (3, 0), (6, 0), (3, 1)], gl := [3, 12, 9, 0, 13, 18, 20, 10, 15, 2, 7, 21, 1, 4, 16, 8, 14, 19], twl := [true, false, true, true, false, true, false, true, true, true, true, false, false, false, false, true, false, false], loo := [5, 17, 6, 11], hc := 4, kap := [0, 1, 2, 0, 1, 1, 2, 0, 3, 2, 0, 3, 2, 1, 1, 3, 2, 1, 1, 2, 0, 3], par := [0, 0, 0, 0, 1, 13, 16, 10, 0, 2, 0, 8, 2, 1, 4, 8, 12, 14, 5, 9, 3, 11], rk := [0, 0, 0, 1, 1, 2, 3, 2, 0, 1, 1, 1, 1, 1, 2, 1, 2, 3, 3, 2, 2, 2], roots := [0, 1, 2, 8], pot := [(0, 0), (0, 0), (-4, -1), (-4, -1), (-4, -1), (-11, -1)], ent := [0, 5, 6, 11, 13, 17], ht := [2, 1, 1, 1, 2, 1], cmb := [(16, 3, 0)], cmn := (1, 0) }
  D := []
  fs := []
  bk := []
  sg := [false, true, false, false, true, false]
  bad := 1
theorem t1_1_ok : t1_1.Ok := by decide +kernel
theorem gt1_1 {t m : ℕ} (c : Cov 4 (-3) t m) : Best m (12 * t + 1) := 
  Tab.good t1_1_ok c rfl rfl rfl

def t1_2 : Tab where
  H := { r := 1, C0 := -2, U0 := -1, d0 := 0, lo := true, Na := -3, k := 6, cur := [(2, -1), (0, 1), (-2, 0), (2, -1), (2, 1), (-4, 0), (4, 1), (3, 0), (5, 0), (0, 1), (5, 0), (-5, -1), (2, 0), (4, 0), (-6, 0), (3, 0), (3, 1), (6, 0)], gl := [3, 9, 12, 0, 18, 13, 20, 15, 10, 1, 8, 21, 2, 5, 17, 7, 19, 14], twl := [true, true, false, true, true, false, false, true, true, true, true, false, false, false, false, true, false, false], loo := [4, 16, 6, 11], hc := 2, kap := [0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0], par := [0, 9, 13, 0, 0, 0, 11, 0, 10, 0, 2, 0, 0, 3, 5, 14, 8, 12, 16, 6, 5, 17], rk := [0, 8, 3, 1, 8, 0, 5, 2, 5, 7, 4, 4, 1, 2, 1, 2, 6, 2, 7, 6, 1, 3], roots := [0, 5], pot := [(-4, 0), (-4, 0), (-4, -1), (-4, -1), (-6, 0), (-5, -1)], ent := [0, 4, 6, 11, 13, 16], ht := [2, 1, 1, 1, 2, 1], cmb := [(9, 6, 0)], cmn := (1, 0) }
  D := []
  fs := []
  bk := []
  sg := [false, true, false, false, true, false]
  bad := 1
theorem t1_2_ok : t1_2.Ok := by decide +kernel
theorem gt1_2 {t m : ℕ} (c : Cov 2 (-3) t m) : Best m (12 * t + 1) := 
  Tab.good t1_2_ok c rfl rfl rfl

def t1_3 : Tab where
  H := { r := 1, C0 := -2, U0 := -1, d0 := 0, lo := true, Na := -3, k := 6, cur := [(2, -1), (0, 1), (-2, 0), (2, -1), (2, 1), (-4, 0), (4, 1), (3, 0), (5, 0), (0, 1), (-5, -1), (5, 0), (2, 0), (4, 0), (-6, 0), (3, 0), (3, 1), (6, 0)], gl := [3, 9, 12, 0, 18, 13, 20, 15, 11, 1, 21, 8, 2, 5, 17, 7, 19, 14], twl := [true, true, false, true, true, false, false, true, true, true, false, true, false, false, false, true, false, false], loo := [4, 16, 6, 10], hc := 3, kap := [0, 1, 0, 0, 1, 2, 1, 2, 1, 1, 0, 1, 0, 0, 2, 2, 1, 0, 1, 1, 2, 0], par := [0, 0, 13, 0, 1, 0, 9, 0, 16, 1, 0, 0, 0, 3, 5, 14, 0, 12, 4, 6, 5, 17], rk := [0, 0, 3, 1, 1, 0, 2, 2, 4, 1, 4, 4, 1, 2, 1, 2, 3, 2, 2, 3, 1, 3], roots := [0, 1, 5], pot := [(-4, 0), (-4, 0), (-4, -1), (1, -1), (-6, 0), (-5, -1)], ent := [0, 4, 6, 10, 13, 16], ht := [2, 1, 1, 1, 2, 1], cmb := [(9, -4, 0)], cmn := (1, 0) }
  D := []
  fs := []
  bk := []
  sg := [false, true, false, false, true, false]
  bad := 1
theorem t1_3_ok : t1_3.Ok := by decide +kernel
theorem gt1_3 {t m : ℕ} (c : Cov 3 (-3) t m) : Best m (12 * t + 1) := 
  Tab.good t1_3_ok c rfl rfl rfl

end HeawoodEmpire
