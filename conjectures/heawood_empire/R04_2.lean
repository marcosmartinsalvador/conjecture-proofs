import conjectures.heawood_empire.Best

/-! # Tables for `n = 12 t + 4` -/

set_option maxRecDepth 100000
namespace HeawoodEmpire
open Head

def t4_3 : Head :=
  { r := 4, C0 := -1, U0 := 0, d0 := 1, lo := true, Na := -1, k := 3, cur := [(2, 0), (4, 2), (6, 2), (2, 0), (2, 1), (-4, -1), (3, 1), (5, 2), (4, 1)], gl := [3, 11, 2, 0, 9, 8, 10, 12, 5], twl := [true, false, false, true, true, false, false, true, false], loo := [4, 6, 1, 7], hc := 1, kap := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], par := [0, 0, 0, 0, 0, 0, 5, 0, 3, 6, 7, 2, 8], rk := [0, 6, 1, 1, 6, 3, 4, 4, 2, 5, 5, 2, 3], roots := [0], pot := [(-6, -2), (-4, -1), (-2, -1)], ent := [1, 4, 6], ht := [1, 1, 1], cmb := [(3, 1, -6)], cmn := (0, 1) }
theorem t4_3_ok : t4_3.BaseOk [] := by decide +kernel
theorem t4_3_fl : Sg.Flips t4_3 [false, true, false] [(5, false), (0, false)] := by decide +kernel
theorem gt4_3 {t m : ℕ} (c : Cov 1 (-1) t m) : Best m (12 * t + 4) := 
  Sg.good t4_3_ok t4_3_fl c (by decide) rfl rfl rfl

end HeawoodEmpire
