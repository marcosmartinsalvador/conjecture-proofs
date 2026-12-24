import conjectures.hibbard_deletion_coin.Statement
import conjectures.hibbard_deletion_coin.Upper

/-! The proof of the claim. -/

namespace Coin

open Finset Function

/-- The coin counts for every deletion. -/
lemma upper_full : ∃ C : ℝ, 0 < C ∧ ∀ n T : ℕ, 2 ≤ n →
    averageDepth BinaryTree.fullJoin n T ≤ C * Real.log n := by
  refine upper_all false (N := 4 * L0 + 4) (F0 := 1) (F1 := 1) zero_le_one zero_le_one Cwin_pos.le
    Cold_pos.le (fun n T _ _ => ?_) fun n M _ _ hn hnM => ?_
  · rw [one_mul]; exact total_first n T
  · exact ⟨Cwin_pos.le, Cold_pos.le, fun t m w h => window_av hn (by omega) t m w h,
      fun t w h => old_av hn (by omega) t w h⟩

/-- The pairs with an age of the first keys, for the textbook rule. -/
lemma first_all {n M : ℕ} [NeZero n] [NeZero M] {T : ℕ} {C : ℝ} (hC : 1 ≤ C)
    (h : ∀ q q' : ℕ, 1 ≤ q → 2 * q ≤ q' → q' ≤ 2 * q + 1 → q' ≤ n →
      av (n := n) (M := M) T (gone true fun x => q ≤ x ∧ x < q') ≤ C * n) (q' : ℕ) :
    1 ≤ q' → q' ≤ n →
      av (n := n) (M := M) T (gone true fun x => x < q') ≤ (Nat.log 2 q' + 1) * (C * n) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  induction q' using Nat.strong_induction_on with
  | _ q' ih =>
    intro h1 h2
    rcases h1.eq_or_lt with rfl | h1
    · have h3 := av_mono (T := T) fun (c : Fin n → Fin M) l _ => gone_zeroT c l
      rw [av_const] at h3
      simp only [Nat.log_one_right, Nat.cast_zero, zero_add, one_mul]
      nlinarith
    · have h3 := ih (q' / 2) (by omega) (by omega) (by omega)
      have h4 := h (q' / 2) q' (by omega) (by omega) (by omega) h2
      have h5 : av (n := n) (M := M) T (gone true fun x => x < q') ≤
          av (n := n) (M := M) T (gone true fun x => x < q' / 2) +
          av (n := n) (M := M) T (gone true fun x => q' / 2 ≤ x ∧ x < q') := by
        rw [← av_add]
        refine av_mono fun c l _ => gone_le_add (fun x hx => ?_) c l
        omega
      have h6 : Nat.log 2 q' = Nat.log 2 (q' / 2) + 1 := Nat.log_of_one_lt_of_le (by norm_num) h1
      rw [h6]; push_cast
      linarith

/-- The textbook rule. -/
lemma upper_textbook : ∃ C : ℝ, 0 < C ∧ ∀ n T : ℕ, 2 ≤ n →
    averageDepth BinaryTree.textbookJoin n T ≤ C * Real.log n := by
  obtain ⟨N1, C1, hN1, hC1, h1⟩ := windowT_av
  obtain ⟨N2, C2, hN2, hC2, h2⟩ := firstT_av
  have hC2' : 0 ≤ C2 := by linarith
  refine upper_all true (N := max N1 N2) (F0 := 2 * C2) (F1 := 4 * C2) (by positivity)
    (by positivity) hC1.le Cold_pos.le (fun n T hn hN => ?_) fun n M _ _ hn hnM => ?_
  · haveI : NeZero n := ⟨by omega⟩
    set M := 2 * (n + T) ^ 2 with hM
    haveI : NeZero M := ⟨by positivity⟩
    have hnM : n + 1 ≤ M := by rw [hM]; nlinarith [Nat.zero_le T]
    refine (total_le (n := n) (T := T) (M := M) le_rfl true _).trans
      (mul_le_mul_of_nonneg_left ?_ (all_pos (by omega)).le)
    have h3 := first_all (n := n) (M := M) (T := T) hC2
      (h2 n M ((le_max_right _ _).trans hN) hnM T) n (by omega) le_rfl
    unfold av at h3
    have h4 := log_two_le (n := n) (by omega)
    have h5 : (0 : ℝ) ≤ C2 * n := by positivity
    nlinarith
  · have hn1 := (le_max_left _ _).trans hn
    exact ⟨hC1.le, Cold_pos.le, fun t m w h => h1 n M hn1 (by omega) t m w h,
      fun t w h => oldT_av (hN1.trans hn1) (by omega) t w h⟩

end Coin

/-- With a fair coin for the side of each deletion, the average depth stays of order `log n`. -/
theorem result : Claim := by
  obtain ⟨C1, h1, h2⟩ := Coin.upper_full
  obtain ⟨C2, h3, h4⟩ := Coin.upper_textbook
  refine ⟨1 / 5, max C1 C2, by norm_num, lt_max_of_lt_left h1, ?_⟩
  rintro join (rfl | rfl) n T hn
  · have h5 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    exact ⟨Coin.lower false hn, (h2 n T hn).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) h5)⟩
  · have h5 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    exact ⟨Coin.lower true hn, (h4 n T hn).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) h5)⟩
