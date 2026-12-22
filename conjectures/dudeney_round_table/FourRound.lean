import conjectures.dudeney_round_table.Four

/-! The repair for the order of `Four.lean`: the colours 0 and r - 4. -/

namespace DudeneyRoundTable
namespace Four
open Ex

def cQ (_ : ℕ) : ℕ := 0
def cP (r : ℕ) : ℕ := r - 4
def wt (r x : ℕ) : Prop := (x % 4 = 3 ∧ 2 * x < r) ∨ (x % 4 = 2 ∧ r < 2 * x) ∨ x = r
def wf (_ x : ℕ) : Prop := x % 4 = 3

variable (m : ℕ)

local macro "cl3 " a:term ", " b:term : tactic => `(tactic| (
  have p1 := P_spec (8 * m + 4) $a
  have p2 := P_spec (8 * m + 4) $b
  dsimp only [E]; unfold Col; (try unfold cP); (try unfold cQ); omega))
local macro "wl3" : tactic => `(tactic| (unfold In; dsimp only [E]; unfold K; (try unfold wt); (try unfold wf); omega))
local macro "zl3 " a:term : tactic => `(tactic| (
  have p1 := P_spec (8 * m + 4) $a
  unfold Zer; dsimp only [E]; unfold Col Z; (try unfold cP); (try unfold cQ); omega))
local macro "il3 " a:term : tactic => `(tactic| (
  have p1 := P_spec (8 * m + 4) $a
  unfold Inf; dsimp only [E]; unfold Col Z; (try unfold cP); (try unfold cQ); omega))

set_option maxHeartbeats 4000000

theorem roundP (hm : 1 ≤ m) : (E m hm).Round (wt (8 * m + 4)) (wf (8 * m + 4)) False False (cQ (8 * m + 4)) (cP (8 * m + 4)) := by
  intro Y g g0 H H0 Hi
  replace H : Glue (E m hm) (wt (8 * m + 4)) (wf (8 * m + 4)) (cQ (8 * m + 4)) (cP (8 * m + 4)) g := H
  have f0 : g (8 * m + 4 - 1) = g0 := by
    refine (H0 (8 * m + 4 - 1) (by omega) (by omega) ?_).symm
    refine Or.inr ⟨by simp, ?_⟩
    zl3 (8 * m + 4 - 1)
  have e1 : g (3) = g (8 * m + 4 - 1) := by
    refine H.a0 (by omega) (by omega) (by omega) ?_ ?_
    · cl3 (3), (8 * m + 4 - 1)
    · wl3
  have f1 : g (3) = g0 := (e1).trans f0
  have e2 : g (3) = g (8 * m + 4) := by
    refine H.a1 (by omega) (by omega) (by omega) ?_ ?_
    · cl3 (3), (8 * m + 4)
    · wl3
  have f2 : g (8 * m + 4) = g0 := (e2.symm).trans f1
  have e3 : g (8 * m + 4 - 4) = g (8 * m + 4) := by
    refine H.b0 (by omega) (by omega) (by omega) ?_ ?_
    · cl3 (8 * m + 4 - 4), (8 * m + 4)
    · wl3
  have f3 : g (8 * m + 4 - 4) = g0 := (e3).trans f2
  have e4 : g (1) = g (8 * m + 4 - 4) := by
    refine H.b1 (by omega) (by omega) (by omega) ?_ ?_
    · cl3 (1), (8 * m + 4 - 4)
    · wl3
  have f4 : g (1) = g0 := (e4).trans f3
  have e5 : g (1) = g (8 * m + 4 - 3) := by
    refine H.b0 (by omega) (by omega) (by omega) ?_ ?_
    · cl3 (1), (8 * m + 4 - 3)
    · wl3
  have f5 : g (8 * m + 4 - 3) = g0 := (e5.symm).trans f4
  have e6 : g (2) = g (8 * m + 4 - 3) := by
    refine H.b1 (by omega) (by omega) (by omega) ?_ ?_
    · cl3 (2), (8 * m + 4 - 3)
    · wl3
  have f6 : g (2) = g0 := (e6).trans f5
  have B : ∀ j, 1 ≤ j → j < m → g (8 * m + 4 + 2 - 4 * j) = g0 → g (8 * m + 4 + 2 - 4 * j) = g0 ∧ g (4 * j + 3) = g0 ∧ g (8 * m + 4 - 1 - 4 * j) = g0 ∧ g (4 * j + 2) = g0 ∧ g (8 * m + 4 - 4 - 4 * j) = g0 ∧ g (4 * j + 1) = g0 ∧ g (8 * m + 4 - 3 - 4 * j) = g0 ∧ g (4 * j) = g0 ∧ g (8 * m + 4 + 2 - 4 * (j + 1)) = g0 := by
    intro j hj1 hj2 b0
    have e1 : g (4 * j + 3) = g (8 * m + 4 + 2 - 4 * j) := by
      refine H.a1 (by omega) (by omega) (by omega) ?_ ?_
      · cl3 (4 * j + 3), (8 * m + 4 + 2 - 4 * j)
      · wl3
    have b1 : g (4 * j + 3) = g0 := (e1).trans b0
    have e2 : g (4 * j + 3) = g (8 * m + 4 - 1 - 4 * j) := by
      refine H.a0 (by omega) (by omega) (by omega) ?_ ?_
      · cl3 (4 * j + 3), (8 * m + 4 - 1 - 4 * j)
      · wl3
    have b2 : g (8 * m + 4 - 1 - 4 * j) = g0 := (e2.symm).trans b1
    have e3 : g (4 * j + 2) = g (8 * m + 4 - 1 - 4 * j) := by
      refine H.b1 (by omega) (by omega) (by omega) ?_ ?_
      · cl3 (4 * j + 2), (8 * m + 4 - 1 - 4 * j)
      · wl3
    have b3 : g (4 * j + 2) = g0 := (e3).trans b2
    have e4 : g (4 * j + 2) = g (8 * m + 4 - 4 - 4 * j) := by
      refine H.b0 (by omega) (by omega) (by omega) ?_ ?_
      · cl3 (4 * j + 2), (8 * m + 4 - 4 - 4 * j)
      · wl3
    have b4 : g (8 * m + 4 - 4 - 4 * j) = g0 := (e4.symm).trans b3
    have e5 : g (4 * j + 1) = g (8 * m + 4 - 4 - 4 * j) := by
      refine H.b1 (by omega) (by omega) (by omega) ?_ ?_
      · cl3 (4 * j + 1), (8 * m + 4 - 4 - 4 * j)
      · wl3
    have b5 : g (4 * j + 1) = g0 := (e5).trans b4
    have e6 : g (4 * j + 1) = g (8 * m + 4 - 3 - 4 * j) := by
      refine H.b0 (by omega) (by omega) (by omega) ?_ ?_
      · cl3 (4 * j + 1), (8 * m + 4 - 3 - 4 * j)
      · wl3
    have b6 : g (8 * m + 4 - 3 - 4 * j) = g0 := (e6.symm).trans b5
    have e7 : g (4 * j) = g (8 * m + 4 - 3 - 4 * j) := by
      refine H.b1 (by omega) (by omega) (by omega) ?_ ?_
      · cl3 (4 * j), (8 * m + 4 - 3 - 4 * j)
      · wl3
    have b7 : g (4 * j) = g0 := (e7).trans b6
    have e8 : g (4 * j) = g (8 * m + 4 + 2 - 4 * (j + 1)) := by
      refine H.b0 (by omega) (by omega) (by omega) ?_ ?_
      · cl3 (4 * j), (8 * m + 4 + 2 - 4 * (j + 1))
      · wl3
    have b8 : g (8 * m + 4 + 2 - 4 * (j + 1)) = g0 := (e8.symm).trans b7
    exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩
  have S : ∀ j, 1 ≤ j → j ≤ m → g (8 * m + 4 + 2 - 4 * j) = g0 := by
    intro j hj1
    induction j, hj1 using Nat.le_induction with
    | base =>
      intro _
      have e : g (2) = g (8 * m + 4 + 2 - 4 * (1)) := by
        refine H.b0 (by omega) (by omega) (by omega) ?_ ?_
        · cl3 (2), (8 * m + 4 + 2 - 4 * (1))
        · wl3
      exact (e.symm).trans f6
    | succ j hj ih => exact fun h => (B j hj (by omega) (ih (by omega))).2.2.2.2.2.2.2.2
  have l0 : g (4 * m + 6) = g0 := by
    have := S (m) (by omega) le_rfl
    rwa [show 8 * m + 4 + 2 - 4 * (m) = 4 * m + 6 by omega] at this
  have d1 : g (4 * m + 3) = g (4 * m + 6) := by
    refine H.a1 (by omega) (by omega) (by omega) ?_ ?_
    · cl3 (4 * m + 3), (4 * m + 6)
    · wl3
  have l1 : g (4 * m + 3) = g0 := (d1).trans l0
  have d2 : g (4 * m + 2) = g (4 * m + 3) := by
    refine H.b1 (by omega) (by omega) (by omega) ?_ ?_
    · cl3 (4 * m + 2), (4 * m + 3)
    · wl3
  have l2 : g (4 * m + 2) = g0 := (d2).trans l1
  have d3 : g (4 * m) = g (4 * m + 2) := by
    refine H.b0 (by omega) (by omega) (by omega) ?_ ?_
    · cl3 (4 * m), (4 * m + 2)
    · wl3
  have l3 : g (4 * m) = g0 := (d3).trans l2
  have d4 : g (4 * m) = g (4 * m + 1) := by
    refine H.b1 (by omega) (by omega) (by omega) ?_ ?_
    · cl3 (4 * m), (4 * m + 1)
    · wl3
  have l4 : g (4 * m + 1) = g0 := (d4.symm).trans l3
  intro x hx1 hx2
  have cs : x = 8 * m + 4 - 1 ∨ x = 3 ∨ x = 8 * m + 4 ∨ x = 8 * m + 4 - 4 ∨ x = 1 ∨ x = 8 * m + 4 - 3 ∨ x = 2 ∨ x = 4 * m + 6 ∨ x = 4 * m + 3 ∨ x = 4 * m + 2 ∨ x = 4 * m ∨ x = 4 * m + 1 ∨ ∃ j, 1 ≤ j ∧ j < m ∧ (x = 8 * m + 4 + 2 - 4 * j ∨ x = 4 * j + 3 ∨ x = 8 * m + 4 - 1 - 4 * j ∨ x = 4 * j + 2 ∨ x = 8 * m + 4 - 4 - 4 * j ∨ x = 4 * j + 1 ∨ x = 8 * m + 4 - 3 - 4 * j ∨ x = 4 * j) := by
    by_contra hc
    simp only [not_or, not_exists, not_and] at hc
    obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, hc⟩ := hc
    have h1 := hc (x / 4)
    have h2 := hc ((8 * m + 4 + 2 - x) / 4)
    have h3 := hc ((8 * m + 4 - 3 - x) / 4)
    omega
  rcases cs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨j, hj1, hj2, cs⟩
  · exact f0
  · exact f1
  · exact f2
  · exact f3
  · exact f4
  · exact f5
  · exact f6
  · exact l0
  · exact l1
  · exact l2
  · exact l3
  · exact l4
  · have := B j hj1 hj2 (S j hj1 (by omega))
    rcases cs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact this.1
    · exact this.2.1
    · exact this.2.2.1
    · exact this.2.2.2.1
    · exact this.2.2.2.2.1
    · exact this.2.2.2.2.2.1
    · exact this.2.2.2.2.2.2.1
    · exact this.2.2.2.2.2.2.2.1

theorem roundQ (hm : 1 ≤ m) : (E m hm).Round (wt (8 * m + 4)) (wf (8 * m + 4)) False False (cP (8 * m + 4)) (cQ (8 * m + 4)) := by
  intro Y g g0 H H0 Hi
  replace H : Glue (E m hm) (wt (8 * m + 4)) (wf (8 * m + 4)) (cP (8 * m + 4)) (cQ (8 * m + 4)) g := H
  have f0 : g (1) = g0 := by
    refine (Hi (1) (by omega) (by omega) ?_).symm
    refine Or.inr ⟨by simp, ?_⟩
    il3 (1)
  have e1 : g (1) = g (2) := by
    refine H.b1 (by omega) (by omega) (by omega) ?_ ?_
    · cl3 (1), (2)
    · wl3
  have f1 : g (2) = g0 := (e1.symm).trans f0
  have e2 : g (2) = g (8 * m + 4) := by
    refine H.b0 (by omega) (by omega) (by omega) ?_ ?_
    · cl3 (2), (8 * m + 4)
    · wl3
  have f2 : g (8 * m + 4) = g0 := (e2.symm).trans f1
  have e3 : g (8 * m + 4 - 1) = g (8 * m + 4) := by
    refine H.a1 (by omega) (by omega) (by omega) ?_ ?_
    · cl3 (8 * m + 4 - 1), (8 * m + 4)
    · wl3
  have f3 : g (8 * m + 4 - 1) = g0 := (e3).trans f2
  have e4 : g (6) = g (8 * m + 4 - 1) := by
    refine H.b1 (by omega) (by omega) (by omega) ?_ ?_
    · cl3 (6), (8 * m + 4 - 1)
    · wl3
  have f4 : g (6) = g0 := (e4).trans f3
  have B : ∀ j, 1 ≤ j → j < m → g (8 * m + 4 - 4 * j) = g0 → g (8 * m + 4 - 4 * j) = g0 ∧ g (4 * j + 1) = g0 ∧ g (8 * m + 4 + 1 - 4 * j) = g0 ∧ g (4 * j) = g0 ∧ g (8 * m + 4 + 2 - 4 * j) = g0 ∧ g (4 * j - 1) = g0 ∧ g (8 * m + 4 - 1 - 4 * j) = g0 ∧ g (4 * j + 6) = g0 ∧ g (8 * m + 4 - 4 * (j + 1)) = g0 := by
    intro j hj1 hj2 b0
    have e1 : g (4 * j + 1) = g (8 * m + 4 - 4 * j) := by
      refine H.b1 (by omega) (by omega) (by omega) ?_ ?_
      · cl3 (4 * j + 1), (8 * m + 4 - 4 * j)
      · wl3
    have b1 : g (4 * j + 1) = g0 := (e1).trans b0
    have e2 : g (4 * j + 1) = g (8 * m + 4 + 1 - 4 * j) := by
      refine H.b0 (by omega) (by omega) (by omega) ?_ ?_
      · cl3 (4 * j + 1), (8 * m + 4 + 1 - 4 * j)
      · wl3
    have b2 : g (8 * m + 4 + 1 - 4 * j) = g0 := (e2.symm).trans b1
    have e3 : g (4 * j) = g (8 * m + 4 + 1 - 4 * j) := by
      refine H.b1 (by omega) (by omega) (by omega) ?_ ?_
      · cl3 (4 * j), (8 * m + 4 + 1 - 4 * j)
      · wl3
    have b3 : g (4 * j) = g0 := (e3).trans b2
    have e4 : g (4 * j) = g (8 * m + 4 + 2 - 4 * j) := by
      refine H.b0 (by omega) (by omega) (by omega) ?_ ?_
      · cl3 (4 * j), (8 * m + 4 + 2 - 4 * j)
      · wl3
    have b4 : g (8 * m + 4 + 2 - 4 * j) = g0 := (e4.symm).trans b3
    have e5 : g (4 * j - 1) = g (8 * m + 4 + 2 - 4 * j) := by
      refine H.a1 (by omega) (by omega) (by omega) ?_ ?_
      · cl3 (4 * j - 1), (8 * m + 4 + 2 - 4 * j)
      · wl3
    have b5 : g (4 * j - 1) = g0 := (e5).trans b4
    have e6 : g (4 * j - 1) = g (8 * m + 4 - 1 - 4 * j) := by
      refine H.a0 (by omega) (by omega) (by omega) ?_ ?_
      · cl3 (4 * j - 1), (8 * m + 4 - 1 - 4 * j)
      · wl3
    have b6 : g (8 * m + 4 - 1 - 4 * j) = g0 := (e6.symm).trans b5
    have e7 : g (4 * j + 6) = g (8 * m + 4 - 1 - 4 * j) := by
      refine H.b1 (by omega) (by omega) (by omega) ?_ ?_
      · cl3 (4 * j + 6), (8 * m + 4 - 1 - 4 * j)
      · wl3
    have b7 : g (4 * j + 6) = g0 := (e7).trans b6
    have e8 : g (4 * j + 6) = g (8 * m + 4 - 4 * (j + 1)) := by
      refine H.b0 (by omega) (by omega) (by omega) ?_ ?_
      · cl3 (4 * j + 6), (8 * m + 4 - 4 * (j + 1))
      · wl3
    have b8 : g (8 * m + 4 - 4 * (j + 1)) = g0 := (e8.symm).trans b7
    exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩
  have S : ∀ j, 1 ≤ j → j ≤ m → g (8 * m + 4 - 4 * j) = g0 := by
    intro j hj1
    induction j, hj1 using Nat.le_induction with
    | base =>
      intro _
      have e : g (6) = g (8 * m + 4 - 4 * (1)) := by
        refine H.b0 (by omega) (by omega) (by omega) ?_ ?_
        · cl3 (6), (8 * m + 4 - 4 * (1))
        · wl3
      exact (e.symm).trans f4
    | succ j hj ih => exact fun h => (B j hj (by omega) (ih (by omega))).2.2.2.2.2.2.2.2
  have l0 : g (4 * m + 4) = g0 := by
    have := S (m) (by omega) le_rfl
    rwa [show 8 * m + 4 - 4 * (m) = 4 * m + 4 by omega] at this
  have d1 : g (4 * m + 1) = g (4 * m + 4) := by
    refine H.b1 (by omega) (by omega) (by omega) ?_ ?_
    · cl3 (4 * m + 1), (4 * m + 4)
    · wl3
  have l1 : g (4 * m + 1) = g0 := (d1).trans l0
  have d2 : g (4 * m + 1) = g (4 * m + 5) := by
    refine H.b0 (by omega) (by omega) (by omega) ?_ ?_
    · cl3 (4 * m + 1), (4 * m + 5)
    · wl3
  have l2 : g (4 * m + 5) = g0 := (d2.symm).trans l1
  have d3 : g (4 * m) = g (4 * m + 5) := by
    refine H.b1 (by omega) (by omega) (by omega) ?_ ?_
    · cl3 (4 * m), (4 * m + 5)
    · wl3
  have l3 : g (4 * m) = g0 := (d3).trans l2
  have d4 : g (4 * m) = g (4 * m + 6) := by
    refine H.b0 (by omega) (by omega) (by omega) ?_ ?_
    · cl3 (4 * m), (4 * m + 6)
    · wl3
  have l4 : g (4 * m + 6) = g0 := (d4.symm).trans l3
  have d5 : g (4 * m - 1) = g (4 * m + 6) := by
    refine H.a1 (by omega) (by omega) (by omega) ?_ ?_
    · cl3 (4 * m - 1), (4 * m + 6)
    · wl3
  have l5 : g (4 * m - 1) = g0 := (d5).trans l4
  have d6 : g (4 * m - 1) = g (4 * m + 3) := by
    refine H.a0 (by omega) (by omega) (by omega) ?_ ?_
    · cl3 (4 * m - 1), (4 * m + 3)
    · wl3
  have l6 : g (4 * m + 3) = g0 := (d6.symm).trans l5
  intro x hx1 hx2
  have cs : x = 1 ∨ x = 2 ∨ x = 8 * m + 4 ∨ x = 8 * m + 4 - 1 ∨ x = 6 ∨ x = 4 * m + 4 ∨ x = 4 * m + 1 ∨ x = 4 * m + 5 ∨ x = 4 * m ∨ x = 4 * m + 6 ∨ x = 4 * m - 1 ∨ x = 4 * m + 3 ∨ ∃ j, 1 ≤ j ∧ j < m ∧ (x = 8 * m + 4 - 4 * j ∨ x = 4 * j + 1 ∨ x = 8 * m + 4 + 1 - 4 * j ∨ x = 4 * j ∨ x = 8 * m + 4 + 2 - 4 * j ∨ x = 4 * j - 1 ∨ x = 8 * m + 4 - 1 - 4 * j ∨ x = 4 * j + 6) := by
    by_contra hc
    simp only [not_or, not_exists, not_and] at hc
    obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, hc⟩ := hc
    have h1 := hc (x / 4)
    have h2 := hc ((8 * m + 4 + 2 - x) / 4)
    have h3 := hc ((x + 1) / 4)
    have h4 := hc ((x - 6) / 4)
    omega
  rcases cs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨j, hj1, hj2, cs⟩
  · exact f0
  · exact f1
  · exact f2
  · exact f3
  · exact f4
  · exact l0
  · exact l1
  · exact l2
  · exact l3
  · exact l4
  · exact l5
  · exact l6
  · have := B j hj1 hj2 (S j hj1 (by omega))
    rcases cs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact this.1
    · exact this.2.1
    · exact this.2.2.1
    · exact this.2.2.2.1
    · exact this.2.2.2.2.1
    · exact this.2.2.2.2.2.1
    · exact this.2.2.2.2.2.2.1
    · exact this.2.2.2.2.2.2.2.1

end Four
end DudeneyRoundTable
