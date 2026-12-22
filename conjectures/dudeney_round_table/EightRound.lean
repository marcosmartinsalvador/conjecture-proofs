import conjectures.dudeney_round_table.Eight

/-! The repair for the order of `Eight.lean`: the colours r - 6 and r - 4. -/

namespace DudeneyRoundTable
namespace Eight
open Ex

def cQ (r : ℕ) : ℕ := r - 6
def cP (r : ℕ) : ℕ := r - 4
def wt (r x : ℕ) : Prop := 2 * x + 6 ≤ r ∨ (x % 2 = 1 ∧ r + 2 ≤ 2 * x ∧ x + 3 ≤ r) ∨ x = r
def wf (r x : ℕ) : Prop := (x % 2 = 1 ∧ r < 2 * x) ∨ 2 * x = r ∨ 2 * x + 2 = r

variable (q : ℕ)

local macro "cl3 " a:term ", " b:term : tactic => `(tactic| (
  have p1 := P_spec (8 * q) $a
  have p2 := P_spec (8 * q) $b
  dsimp only [E]; unfold Col; (try unfold cP); (try unfold cQ); omega))
local macro "wl3 " a:term : tactic => `(tactic| (
  have b1 := b_spec (8 * q) $a
  unfold In; dsimp only [E]; unfold K; (try unfold wt); (try unfold wf); omega))
local macro "zl3 " a:term : tactic => `(tactic| (
  have p1 := P_spec (8 * q) $a
  unfold Zer; dsimp only [E]; unfold Col Z; (try unfold cP); (try unfold cQ); omega))
local macro "il3 " a:term : tactic => `(tactic| (
  have p1 := P_spec (8 * q) $a
  unfold Inf; dsimp only [E]; unfold Col Z; (try unfold cP); (try unfold cQ); omega))

set_option maxHeartbeats 4000000

theorem roundP (hm : 2 ≤ q) : (E q hm).Round (wt (8 * q)) (wf (8 * q)) False True (cQ (8 * q)) (cP (8 * q)) := by
  intro Y g g0 H H0 Hi
  replace H : Glue (E q hm) (wt (8 * q)) (wf (8 * q)) (cQ (8 * q)) (cP (8 * q)) g := H
  have f0 : g (8 * q - 1) = g0 := by
    refine (H0 (8 * q - 1) (by omega) (by omega) ?_).symm
    refine Or.inr ⟨by simp, ?_⟩
    zl3 (8 * q - 1)
  have e1 : g (8 * q - 3) = g (8 * q - 1) := by
    refine H.a0 (by omega) (by omega) (by omega) ?_ ?_
    · cl3 (8 * q - 3), (8 * q - 1)
    · wl3 (8 * q - 3)
  have f1 : g (8 * q - 3) = g0 := (e1).trans f0
  have e2 : g (8 * q - 3) = g (8 * q) := by
    refine H.a1 (by omega) (by omega) (by omega) ?_ ?_
    · cl3 (8 * q - 3), (8 * q)
    · wl3 (8 * q - 3)
  have f2 : g (8 * q) = g0 := (e2.symm).trans f1
  have B : ∀ j, 0 ≤ j → j < q - 2 → g (8 * q - 4 - 4 * j) = g0 → g (8 * q - 4 - 4 * j) = g0 ∧ g (4 * j + 1) = g0 ∧ g (8 * q - 5 - 4 * j) = g0 ∧ g (4 * j + 4) = g0 ∧ g (8 * q - 2 - 4 * j) = g0 ∧ g (4 * j + 3) = g0 ∧ g (8 * q - 7 - 4 * j) = g0 ∧ g (4 * j + 2) = g0 ∧ g (8 * q - 4 - 4 * (j + 1)) = g0 := by
    intro j hj1 hj2 b0
    have e1 : g (4 * j + 1) = g (8 * q - 4 - 4 * j) := by
      refine H.b1 (by omega) (by omega) (by omega) ?_ ?_
      · cl3 (4 * j + 1), (8 * q - 4 - 4 * j)
      · wl3 (4 * j + 1)
    have b1 : g (4 * j + 1) = g0 := (e1).trans b0
    have e2 : g (4 * j + 1) = g (8 * q - 5 - 4 * j) := by
      refine H.a0 (by omega) (by omega) (by omega) ?_ ?_
      · cl3 (4 * j + 1), (8 * q - 5 - 4 * j)
      · wl3 (4 * j + 1)
    have b2 : g (8 * q - 5 - 4 * j) = g0 := (e2.symm).trans b1
    have e3 : g (4 * j + 4) = g (8 * q - 5 - 4 * j) := by
      refine H.a1 (by omega) (by omega) (by omega) ?_ ?_
      · cl3 (4 * j + 4), (8 * q - 5 - 4 * j)
      · wl3 (4 * j + 4)
    have b3 : g (4 * j + 4) = g0 := (e3).trans b2
    have e4 : g (4 * j + 4) = g (8 * q - 2 - 4 * j) := by
      refine H.b0 (by omega) (by omega) (by omega) ?_ ?_
      · cl3 (4 * j + 4), (8 * q - 2 - 4 * j)
      · wl3 (4 * j + 4)
    have b4 : g (8 * q - 2 - 4 * j) = g0 := (e4.symm).trans b3
    have e5 : g (4 * j + 3) = g (8 * q - 2 - 4 * j) := by
      refine H.b1 (by omega) (by omega) (by omega) ?_ ?_
      · cl3 (4 * j + 3), (8 * q - 2 - 4 * j)
      · wl3 (4 * j + 3)
    have b5 : g (4 * j + 3) = g0 := (e5).trans b4
    have e6 : g (4 * j + 3) = g (8 * q - 7 - 4 * j) := by
      refine H.a0 (by omega) (by omega) (by omega) ?_ ?_
      · cl3 (4 * j + 3), (8 * q - 7 - 4 * j)
      · wl3 (4 * j + 3)
    have b6 : g (8 * q - 7 - 4 * j) = g0 := (e6.symm).trans b5
    have e7 : g (4 * j + 2) = g (8 * q - 7 - 4 * j) := by
      refine H.a1 (by omega) (by omega) (by omega) ?_ ?_
      · cl3 (4 * j + 2), (8 * q - 7 - 4 * j)
      · wl3 (4 * j + 2)
    have b7 : g (4 * j + 2) = g0 := (e7).trans b6
    have e8 : g (4 * j + 2) = g (8 * q - 4 - 4 * (j + 1)) := by
      refine H.b0 (by omega) (by omega) (by omega) ?_ ?_
      · cl3 (4 * j + 2), (8 * q - 4 - 4 * (j + 1))
      · wl3 (4 * j + 2)
    have b8 : g (8 * q - 4 - 4 * (j + 1)) = g0 := (e8.symm).trans b7
    exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩
  have S : ∀ j, 0 ≤ j → j ≤ q - 2 → g (8 * q - 4 - 4 * j) = g0 := by
    intro j hj1
    induction j, hj1 using Nat.le_induction with
    | base =>
      intro _
      have e : g (8 * q - 4 - 4 * (0)) = g (8 * q) := by
        refine H.b0 (by omega) (by omega) (by omega) ?_ ?_
        · cl3 (8 * q - 4 - 4 * (0)), (8 * q)
        · wl3 (8 * q - 4 - 4 * (0))
      exact (e).trans f2
    | succ j hj ih => exact fun h => (B j hj (by omega) (ih (by omega))).2.2.2.2.2.2.2.2
  have l0 : g (4 * q + 4) = g0 := by
    have := S (q - 2) (by omega) le_rfl
    rwa [show 8 * q - 4 - 4 * (q  -  2) = 4 * q + 4 by omega] at this
  have d1 : g (4 * q - 7) = g (4 * q + 4) := by
    refine H.b1 (by omega) (by omega) (by omega) ?_ ?_
    · cl3 (4 * q - 7), (4 * q + 4)
    · wl3 (4 * q - 7)
  have l1 : g (4 * q - 7) = g0 := (d1).trans l0
  have d2 : g (4 * q - 7) = g (4 * q + 3) := by
    refine H.a0 (by omega) (by omega) (by omega) ?_ ?_
    · cl3 (4 * q - 7), (4 * q + 3)
    · wl3 (4 * q - 7)
  have l2 : g (4 * q + 3) = g0 := (d2.symm).trans l1
  have d3 : g (4 * q - 4) = g (4 * q + 3) := by
    refine H.a1 (by omega) (by omega) (by omega) ?_ ?_
    · cl3 (4 * q - 4), (4 * q + 3)
    · wl3 (4 * q - 4)
  have l3 : g (4 * q - 4) = g0 := (d3).trans l2
  have d4 : g (4 * q - 4) = g (4 * q + 6) := by
    refine H.b0 (by omega) (by omega) (by omega) ?_ ?_
    · cl3 (4 * q - 4), (4 * q + 6)
    · wl3 (4 * q - 4)
  have l4 : g (4 * q + 6) = g0 := (d4.symm).trans l3
  have d5 : g (4 * q - 5) = g (4 * q + 6) := by
    refine H.b1 (by omega) (by omega) (by omega) ?_ ?_
    · cl3 (4 * q - 5), (4 * q + 6)
    · wl3 (4 * q - 5)
  have l5 : g (4 * q - 5) = g0 := (d5).trans l4
  have d6 : g (4 * q - 5) = g (4 * q + 1) := by
    refine H.a0 (by omega) (by omega) (by omega) ?_ ?_
    · cl3 (4 * q - 5), (4 * q + 1)
    · wl3 (4 * q - 5)
  have l6 : g (4 * q + 1) = g0 := (d6.symm).trans l5
  have d7 : g (4 * q - 6) = g (4 * q + 1) := by
    refine H.a1 (by omega) (by omega) (by omega) ?_ ?_
    · cl3 (4 * q - 6), (4 * q + 1)
    · wl3 (4 * q - 6)
  have l7 : g (4 * q - 6) = g0 := (d7).trans l6
  have d8 : g (4 * q - 6) = g (4 * q - 2) := by
    refine H.b0 (by omega) (by omega) (by omega) ?_ ?_
    · cl3 (4 * q - 6), (4 * q - 2)
    · wl3 (4 * q - 6)
  have l8 : g (4 * q - 2) = g0 := (d8.symm).trans l7
  have d9 : g (4 * q - 3) = g (4 * q - 2) := by
    refine H.b1 (by omega) (by omega) (by omega) ?_ ?_
    · cl3 (4 * q - 3), (4 * q - 2)
    · wl3 (4 * q - 3)
  have l9 : g (4 * q - 3) = g0 := (d9).trans l8
  have d10 : g (4 * q - 3) = g (4 * q - 1) := by
    refine H.a0 (by omega) (by omega) (by omega) ?_ ?_
    · cl3 (4 * q - 3), (4 * q - 1)
    · wl3 (4 * q - 3)
  have l10 : g (4 * q - 1) = g0 := (d10.symm).trans l9
  have d11 : g (4 * q - 1) = g (4 * q + 2) := by
    refine H.b1 (by omega) (by omega) (by omega) ?_ ?_
    · cl3 (4 * q - 1), (4 * q + 2)
    · wl3 (4 * q - 1)
  have l11 : g (4 * q + 2) = g0 := (d11.symm).trans l10
  have d12 : g (4 * q) = g (4 * q + 2) := by
    refine H.b0 (by omega) (by omega) (by omega) ?_ ?_
    · cl3 (4 * q), (4 * q + 2)
    · wl3 (4 * q)
  have l12 : g (4 * q) = g0 := (d12).trans l11
  intro x hx1 hx2
  have cs : x = 8 * q - 1 ∨ x = 8 * q - 3 ∨ x = 8 * q ∨ x = 4 * q + 4 ∨ x = 4 * q - 7 ∨ x = 4 * q + 3 ∨ x = 4 * q - 4 ∨ x = 4 * q + 6 ∨ x = 4 * q - 5 ∨ x = 4 * q + 1 ∨ x = 4 * q - 6 ∨ x = 4 * q - 2 ∨ x = 4 * q - 3 ∨ x = 4 * q - 1 ∨ x = 4 * q + 2 ∨ x = 4 * q ∨ ∃ j, 0 ≤ j ∧ j < q - 2 ∧ (x = 8 * q - 4 - 4 * j ∨ x = 4 * j + 1 ∨ x = 8 * q - 5 - 4 * j ∨ x = 4 * j + 4 ∨ x = 8 * q - 2 - 4 * j ∨ x = 4 * j + 3 ∨ x = 8 * q - 7 - 4 * j ∨ x = 4 * j + 2) := by
    by_contra hc
    simp only [not_or, not_exists, not_and] at hc
    obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, hc⟩ := hc
    have h0 := hc ((x - 1) / 4)
    have h1 := hc ((8 * q - 2 - x) / 4)
    have h2 := hc ((8 * q - 4 - x) / 4)
    omega
  rcases cs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨j, hj1, hj2, cs⟩
  · exact f0
  · exact f1
  · exact f2
  · exact l0
  · exact l1
  · exact l2
  · exact l3
  · exact l4
  · exact l5
  · exact l6
  · exact l7
  · exact l8
  · exact l9
  · exact l10
  · exact l11
  · exact l12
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

theorem roundQ (hm : 2 ≤ q) : (E q hm).Round (wt (8 * q)) (wf (8 * q)) False True (cP (8 * q)) (cQ (8 * q)) := by
  intro Y g g0 H H0 Hi
  replace H : Glue (E q hm) (wt (8 * q)) (wf (8 * q)) (cP (8 * q)) (cQ (8 * q)) g := H
  have f0 : g (8 * q - 4) = g0 := by
    refine (H0 (8 * q - 4) (by omega) (by omega) ?_).symm
    refine Or.inr ⟨by simp, ?_⟩
    zl3 (8 * q - 4)
  have e1 : g (8 * q - 4) = g (8 * q - 1) := by
    refine H.b1 (by omega) (by omega) (by omega) ?_ ?_
    · cl3 (8 * q - 4), (8 * q - 1)
    · wl3 (8 * q - 4)
  have f1 : g (8 * q - 1) = g0 := (e1.symm).trans f0
  have e2 : g (8 * q - 1) = g (8 * q) := by
    refine H.a1 (by omega) (by omega) (by omega) ?_ ?_
    · cl3 (8 * q - 1), (8 * q)
    · wl3 (8 * q - 1)
  have f2 : g (8 * q) = g0 := (e2.symm).trans f1
  have e3 : g (8 * q - 2) = g (8 * q) := by
    refine H.b0 (by omega) (by omega) (by omega) ?_ ?_
    · cl3 (8 * q - 2), (8 * q)
    · wl3 (8 * q - 2)
  have f3 : g (8 * q - 2) = g0 := (e3).trans f2
  have e4 : g (1) = g (8 * q - 2) := by
    refine H.b1 (by omega) (by omega) (by omega) ?_ ?_
    · cl3 (1), (8 * q - 2)
    · wl3 (1)
  have f4 : g (1) = g0 := (e4).trans f3
  have e5 : g (1) = g (8 * q - 3) := by
    refine H.a0 (by omega) (by omega) (by omega) ?_ ?_
    · cl3 (1), (8 * q - 3)
    · wl3 (1)
  have f5 : g (8 * q - 3) = g0 := (e5.symm).trans f4
  have B : ∀ j, 0 ≤ j → j < q - 2 → g (4 * j + 4) = g0 → g (4 * j + 4) = g0 ∧ g (8 * q - 8 - 4 * j) = g0 ∧ g (4 * j + 3) = g0 ∧ g (8 * q - 5 - 4 * j) = g0 ∧ g (4 * j + 2) = g0 ∧ g (8 * q - 6 - 4 * j) = g0 ∧ g (4 * j + 5) = g0 ∧ g (8 * q - 7 - 4 * j) = g0 ∧ g (4 * (j + 1) + 4) = g0 := by
    intro j hj1 hj2 b0
    have e1 : g (4 * j + 4) = g (8 * q - 8 - 4 * j) := by
      refine H.b0 (by omega) (by omega) (by omega) ?_ ?_
      · cl3 (4 * j + 4), (8 * q - 8 - 4 * j)
      · wl3 (4 * j + 4)
    have b1 : g (8 * q - 8 - 4 * j) = g0 := (e1.symm).trans b0
    have e2 : g (4 * j + 3) = g (8 * q - 8 - 4 * j) := by
      refine H.b1 (by omega) (by omega) (by omega) ?_ ?_
      · cl3 (4 * j + 3), (8 * q - 8 - 4 * j)
      · wl3 (4 * j + 3)
    have b2 : g (4 * j + 3) = g0 := (e2).trans b1
    have e3 : g (4 * j + 3) = g (8 * q - 5 - 4 * j) := by
      refine H.a0 (by omega) (by omega) (by omega) ?_ ?_
      · cl3 (4 * j + 3), (8 * q - 5 - 4 * j)
      · wl3 (4 * j + 3)
    have b3 : g (8 * q - 5 - 4 * j) = g0 := (e3.symm).trans b2
    have e4 : g (4 * j + 2) = g (8 * q - 5 - 4 * j) := by
      refine H.a1 (by omega) (by omega) (by omega) ?_ ?_
      · cl3 (4 * j + 2), (8 * q - 5 - 4 * j)
      · wl3 (4 * j + 2)
    have b4 : g (4 * j + 2) = g0 := (e4).trans b3
    have e5 : g (4 * j + 2) = g (8 * q - 6 - 4 * j) := by
      refine H.b0 (by omega) (by omega) (by omega) ?_ ?_
      · cl3 (4 * j + 2), (8 * q - 6 - 4 * j)
      · wl3 (4 * j + 2)
    have b5 : g (8 * q - 6 - 4 * j) = g0 := (e5.symm).trans b4
    have e6 : g (4 * j + 5) = g (8 * q - 6 - 4 * j) := by
      refine H.b1 (by omega) (by omega) (by omega) ?_ ?_
      · cl3 (4 * j + 5), (8 * q - 6 - 4 * j)
      · wl3 (4 * j + 5)
    have b6 : g (4 * j + 5) = g0 := (e6).trans b5
    have e7 : g (4 * j + 5) = g (8 * q - 7 - 4 * j) := by
      refine H.a0 (by omega) (by omega) (by omega) ?_ ?_
      · cl3 (4 * j + 5), (8 * q - 7 - 4 * j)
      · wl3 (4 * j + 5)
    have b7 : g (8 * q - 7 - 4 * j) = g0 := (e7.symm).trans b6
    have e8 : g (4 * (j + 1) + 4) = g (8 * q - 7 - 4 * j) := by
      refine H.a1 (by omega) (by omega) (by omega) ?_ ?_
      · cl3 (4 * (j + 1) + 4), (8 * q - 7 - 4 * j)
      · wl3 (4 * (j + 1) + 4)
    have b8 : g (4 * (j + 1) + 4) = g0 := (e8).trans b7
    exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩
  have S : ∀ j, 0 ≤ j → j ≤ q - 2 → g (4 * j + 4) = g0 := by
    intro j hj1
    induction j, hj1 using Nat.le_induction with
    | base =>
      intro _
      have e : g (4 * (0) + 4) = g (8 * q - 3) := by
        refine H.a1 (by omega) (by omega) (by omega) ?_ ?_
        · cl3 (4 * (0) + 4), (8 * q - 3)
        · wl3 (4 * (0) + 4)
      exact (e).trans f5
    | succ j hj ih => exact fun h => (B j hj (by omega) (ih (by omega))).2.2.2.2.2.2.2.2
  have l0 : g (4 * q - 4) = g0 := by
    have := S (q - 2) (by omega) le_rfl
    rwa [show 4 * (q  -  2) + 4 = 4 * q - 4 by omega] at this
  have d1 : g (4 * q - 4) = g (4 * q - 2) := by
    refine H.b0 (by omega) (by omega) (by omega) ?_ ?_
    · cl3 (4 * q - 4), (4 * q - 2)
    · wl3 (4 * q - 4)
  have l1 : g (4 * q - 2) = g0 := (d1.symm).trans l0
  have d2 : g (4 * q - 5) = g (4 * q - 2) := by
    refine H.b1 (by omega) (by omega) (by omega) ?_ ?_
    · cl3 (4 * q - 5), (4 * q - 2)
    · wl3 (4 * q - 5)
  have l2 : g (4 * q - 5) = g0 := (d2).trans l1
  have d3 : g (4 * q - 5) = g (4 * q + 3) := by
    refine H.a0 (by omega) (by omega) (by omega) ?_ ?_
    · cl3 (4 * q - 5), (4 * q + 3)
    · wl3 (4 * q - 5)
  have l3 : g (4 * q + 3) = g0 := (d3.symm).trans l2
  have d4 : g (4 * q - 6) = g (4 * q + 3) := by
    refine H.a1 (by omega) (by omega) (by omega) ?_ ?_
    · cl3 (4 * q - 6), (4 * q + 3)
    · wl3 (4 * q - 6)
  have l4 : g (4 * q - 6) = g0 := (d4).trans l3
  have d5 : g (4 * q - 6) = g (4 * q + 2) := by
    refine H.b0 (by omega) (by omega) (by omega) ?_ ?_
    · cl3 (4 * q - 6), (4 * q + 2)
    · wl3 (4 * q - 6)
  have l5 : g (4 * q + 2) = g0 := (d5.symm).trans l4
  have d6 : g (4 * q - 3) = g (4 * q + 2) := by
    refine H.b1 (by omega) (by omega) (by omega) ?_ ?_
    · cl3 (4 * q - 3), (4 * q + 2)
    · wl3 (4 * q - 3)
  have l6 : g (4 * q - 3) = g0 := (d6).trans l5
  have d7 : g (4 * q - 3) = g (4 * q + 1) := by
    refine H.a0 (by omega) (by omega) (by omega) ?_ ?_
    · cl3 (4 * q - 3), (4 * q + 1)
    · wl3 (4 * q - 3)
  have l7 : g (4 * q + 1) = g0 := (d7.symm).trans l6
  have d8 : g (4 * q) = g (4 * q + 1) := by
    refine H.a1 (by omega) (by omega) (by omega) ?_ ?_
    · cl3 (4 * q), (4 * q + 1)
    · wl3 (4 * q)
  have l8 : g (4 * q) = g0 := (d8).trans l7
  have d9 : g (4 * q - 1) = g (4 * q) := by
    refine H.b1 (by omega) (by omega) (by omega) ?_ ?_
    · cl3 (4 * q - 1), (4 * q)
    · wl3 (4 * q - 1)
  have l9 : g (4 * q - 1) = g0 := (d9).trans l8
  intro x hx1 hx2
  have cs : x = 8 * q - 4 ∨ x = 8 * q - 1 ∨ x = 8 * q ∨ x = 8 * q - 2 ∨ x = 1 ∨ x = 8 * q - 3 ∨ x = 4 * q - 4 ∨ x = 4 * q - 2 ∨ x = 4 * q - 5 ∨ x = 4 * q + 3 ∨ x = 4 * q - 6 ∨ x = 4 * q + 2 ∨ x = 4 * q - 3 ∨ x = 4 * q + 1 ∨ x = 4 * q ∨ x = 4 * q - 1 ∨ ∃ j, 0 ≤ j ∧ j < q - 2 ∧ (x = 4 * j + 4 ∨ x = 8 * q - 8 - 4 * j ∨ x = 4 * j + 3 ∨ x = 8 * q - 5 - 4 * j ∨ x = 4 * j + 2 ∨ x = 8 * q - 6 - 4 * j ∨ x = 4 * j + 5 ∨ x = 8 * q - 7 - 4 * j) := by
    by_contra hc
    simp only [not_or, not_exists, not_and] at hc
    obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, hc⟩ := hc
    have h0 := hc ((x - 2) / 4)
    have h1 := hc ((8 * q - 5 - x) / 4)
    omega
  rcases cs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨j, hj1, hj2, cs⟩
  · exact f0
  · exact f1
  · exact f2
  · exact f3
  · exact f4
  · exact f5
  · exact l0
  · exact l1
  · exact l2
  · exact l3
  · exact l4
  · exact l5
  · exact l6
  · exact l7
  · exact l8
  · exact l9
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

end Eight
end DudeneyRoundTable
