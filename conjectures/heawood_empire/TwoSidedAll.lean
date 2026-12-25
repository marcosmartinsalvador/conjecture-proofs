import conjectures.heawood_empire.BestSmall
import conjectures.heawood_empire.BestLarge
import conjectures.heawood_empire.Sphere

/-! # Heawood's empire problem on every ordinary surface -/

namespace HeawoodEmpire

theorem best2_all (m n : ℕ) (hm : 2 ≤ m) (h : 6 * m < n) : Best2 m n := by
  rcases Nat.lt_or_ge n 169 with h1 | h1
  · exact best_small hm h h1
  by_cases h6 : n % 6 = 0
  · rcases Nat.lt_or_ge n 235 with h2 | h2
    · exact best_six hm h h1 h2 h6
    · exact best_large hm h h1 fun _ => h2
  · exact best_large hm h h1 fun h' => absurd h' h6

theorem twoSidedClaim : TwoSidedClaim :=
  twoSided_of_best (fun m hm => sphere m hm) best2_all

end HeawoodEmpire
