import conjectures.heawood_empire.NumTwo

/-! # What is asked of one table, as one decidable statement -/

namespace HeawoodEmpire
namespace Tw2

def Chk0 (T : Num) (W : Tw2) : Prop := ∃ k0 : 0 < T.k,
  OkB (W.F T k0) (W.B T k0) [] W.mis (W.turnsL T k0) ∧ 3 < T.n * (3 * T.k) ∧
    3 * T.k * T.n + 12 * (W.B T k0).length < T.n * (T.n - 1) + 12 ∧
    12 ∣ 3 * T.k * T.n + 6 * (T.n * T.m) ∧ 2 * (W.turnsL T k0).length ≤ T.m
instance (T W) : Decidable (Chk0 T W) := by unfold Chk0; infer_instance

def Chk1 (T : Num) (W : Tw2) : Prop := ∃ k0 : 0 < T.k,
  OkB (W.F T k0) (W.B T k0) (W.G T k0) W.mis (W.turnsL T k0) ∧ OkG (W.G T k0) (W.turnsL T k0) ∧ 3 < T.n * (3 * T.k) ∧
    3 * T.k * T.n + 12 * (W.B T k0).length + 12 * (W.G T k0).length < T.n * (T.n - 1) + 6 * T.n + 12 ∧
    2 * (W.G T k0).length ≤ T.n * 2 ∧ 12 ∣ 3 * T.k * T.n + 6 * (T.n * T.m)
instance (T W) : Decidable (Chk1 T W) := by unfold Chk1; infer_instance

theorem all0 {T : Num} {W : Tw2} (hA : OkA T) (h : Chk0 T W) (j : ℕ) (hj : j ≤ W.tn.length) :
    Best2 (T.m - 2 * j) T.n := by
  obtain ⟨k0, h1, h2, h3, h4, h5⟩ := h
  exact best0 hA k0 h1 h2 h3 h4 h5 (by simpa [turnsL] using hj)

theorem all1 {T : Num} {W : Tw2} (hA : OkA T) (h : Chk1 T W) (j : ℕ) (hj : j ≤ W.tn.length) (hm : 2 * j + 1 < T.m) :
    Best2 (T.m - 1 - 2 * j) T.n := by
  obtain ⟨k0, h1, h2, h3, h4, h5, h6⟩ := h
  exact best1 hA k0 h1 h2 h3 h4 h5 h6 (by simpa [turnsL] using hj) hm

end Tw2
end HeawoodEmpire
