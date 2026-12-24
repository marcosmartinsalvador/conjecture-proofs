import conjectures.meir_moser_squares.SoundStep
import conjectures.meir_moser_squares.Final
import conjectures.meir_moser_squares.Extend

/-!
**The first state and the last step.**
-/

namespace MeirMoser.Check

open Finset

theorem capR_nonneg (C : List ℕ) (l : ℕ) : 0 ≤ capR C l := by unfold capR; split_ifs <;> positivity

/-- The state before the first part: no entry of the table is used and the books are empty. -/
theorem Mid.first (T : Tab) (C : List ℕ) {W H : ℝ} {S : Multiset (ℝ × ℝ)} {w h e : ℕ} {B : List ℕ} (h1 : Near e w W) (h2 : Near e h H) (h3 : 0 ≤ W) (h4 : 0 ≤ H)
    (h5 : StkR (unS B Stk.nil) S) : Mid T ((W, H) ::ₘ S) C w h e B 1 0 := by
  refine ⟨le_rfl, W, H, S, 0, 0, ∅, h1, h2, h3, h4, h5, by simpa using Move.refl _, ?_, fun r hr => absurd hr (Multiset.notMem_zero r),
    fun r hr => absurd hr (Multiset.notMem_zero r), by simp, fun l _ => ?_⟩
  · exact ⟨fun _ => 0, fun t' h h' => by omega, by simp⟩
  · have : widthIn 0 l = 0 := by simp [widthIn]
    rw [this]; exact capR_nonneg C l

/-- **From the last state to the claim.** `N` is the number of entries of the table, `S₀` are the free boxes when the squares below 2000 stand. -/
theorem claim_of_last {T : Tab} {N : ℕ} {S₀ : Multiset (ℝ × ℝ)} {x y : ℝ} {L : List ℕ} {w h e A : ℕ} (hT : TabOk T N) (hx : 0 < x) (hy : 0 < y)
    (ha : x * y = Real.pi ^ 2 / 6 - 1) (h0 : Move {(x, y)} (Ico 2 2000) S₀) (g : Mid T S₀ (unC L) w h e [] (N + 1) A)
    (hl : last L 1024 = true) (h1 : 2 ^ 76 + e ≤ w) (h2 : w + e ≤ 2 ^ 86) (h3 : 10000 * A ≤ 65 * 2 ^ 96) : Claim := by
  obtain ⟨P, Q, R, E, G⟩ := Mid.start hT hx hy ha h0 g hl h1 h2 h3
  exact claim_of_start G

end MeirMoser.Check
