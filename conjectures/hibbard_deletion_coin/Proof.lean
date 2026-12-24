import conjectures.hibbard_deletion_coin.Statement
import conjectures.hibbard_deletion_coin.Sharp

/-! The proof of the claim. -/

namespace Coin

open Finset Function

/-- The first rule. -/
lemma upper_full : ∃ C : ℝ, 0 < C ∧ ∀ (o : Way) (n T : ℕ), 2 ≤ n →
    avg false o n T ≤ C * Real.log n := by
  refine upper_all false (N := N0) (F0 := 1) (F1 := 1) zero_le_one zero_le_one Cwin_pos.le
    Cold_pos.le (fun o n T _ _ => ?_) fun n M _ _ hn hnM => ?_
  · rw [one_mul]; exact total_first o n T
  · exact ⟨Cwin_pos.le, Cold_pos.le, fun o t m w h => window_av hn (by omega) o t m w h,
      fun o t w h => old_av hn (by omega) o t w h⟩

/-- The pairs with an age of the first keys, for the textbook rule. -/
lemma first_all {n M : ℕ} [NeZero n] [NeZero M] {o : Way} {T : ℕ} {C : ℝ} (hC : 1 ≤ C)
    (h : ∀ q q' : ℕ, 1 ≤ q → 2 * q ≤ q' → q' ≤ 2 * q + 1 → q' ≤ n →
      av (n := n) (M := M) o T (gone true fun x => q ≤ x ∧ x < q') ≤ C * n) (q' : ℕ) :
    1 ≤ q' → q' ≤ n →
      av (n := n) (M := M) o T (gone true fun x => x < q') ≤ (Nat.log 2 q' + 1) * (C * n) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  induction q' using Nat.strong_induction_on with
  | _ q' ih =>
    intro h1 h2
    rcases h1.eq_or_lt with rfl | h1
    · have h3 := av_mono (o := o) (T := T) fun (c : Fin n → Fin M) l _ => gone_zeroT c l
      rw [av_const] at h3
      simp only [Nat.log_one_right, Nat.cast_zero, zero_add, one_mul]
      nlinarith
    · have h3 := ih (q' / 2) (by omega) (by omega) (by omega)
      have h4 := h (q' / 2) q' (by omega) (by omega) (by omega) h2
      have h5 : av (n := n) (M := M) o T (gone true fun x => x < q') ≤
          av (n := n) (M := M) o T (gone true fun x => x < q' / 2) +
          av (n := n) (M := M) o T (gone true fun x => q' / 2 ≤ x ∧ x < q') := by
        rw [← av_add]
        refine av_mono fun c l _ => gone_le_add (fun x hx => ?_) c l
        omega
      have h6 : Nat.log 2 q' = Nat.log 2 (q' / 2) + 1 := Nat.log_of_one_lt_of_le (by norm_num) h1
      rw [h6]; push_cast
      linarith

/-- The textbook rule. -/
lemma upper_textbook : ∃ C : ℝ, 0 < C ∧ ∀ (o : Way) (n T : ℕ), 2 ≤ n →
    avg true o n T ≤ C * Real.log n := by
  obtain ⟨N1, C1, hN1, hC1, h1⟩ := windowT_av
  obtain ⟨N2, C2, hN2, hC2, h2⟩ := firstT_av
  have hC2' : 0 ≤ C2 := by linarith
  refine upper_all true (N := max N1 N2) (F0 := 2 * C2) (F1 := 4 * C2) (by positivity)
    (by positivity) hC1.le Cold_pos.le (fun o n T hn hN => ?_) fun n M _ _ hn hnM => ?_
  · haveI : NeZero n := ⟨by omega⟩
    set M := 2 * (n + T) ^ 2 with hM
    haveI : NeZero M := ⟨by positivity⟩
    have hnM : n + 1 ≤ M := by rw [hM]; nlinarith [Nat.zero_le T]
    refine (total_le (n := n) (T := T) (M := M) le_rfl true o _).trans
      (mul_le_mul_of_nonneg_left ?_ (all_pos (by omega)).le)
    have h3 := first_all (n := n) (M := M) (o := o) (T := T) hC2
      (h2 n M ((le_max_right _ _).trans hN) hnM o T) n (by omega) le_rfl
    unfold av at h3
    have h4 := log_two_le (n := n) (by omega)
    have h5 : (0 : ℝ) ≤ C2 * n := by positivity
    nlinarith
  · have hn1 := (le_max_left _ _).trans hn
    exact ⟨hC1.le, Cold_pos.le, fun o t m w h => h1 n M hn1 (by omega) o t m w h,
      fun o t w h => oldT_av (hN1.trans hn1) (by omega) o t w h⟩

/-! ### Turns and coins -/

lemma afterUpdates_congr (join : Bool → BinaryTree ℕ → BinaryTree ℕ → BinaryTree ℕ) (n : ℕ)
    (key pick : ℕ → ℕ) {side side' : ℕ → Bool} : ∀ T : ℕ, (∀ t < T, side t = side' t) →
      afterUpdates join n key pick side T = afterUpdates join n key pick side' T
  | 0, _ => rfl
  | T + 1, h => by
    simp only [afterUpdates]
    rw [afterUpdates_congr join n key pick T fun t ht => h t (by omega), h T (by omega)]

lemma averageDepth_congr (join : Bool → BinaryTree ℕ → BinaryTree ℕ → BinaryTree ℕ) {n T : ℕ}
    {side side' : ℕ → Bool} (h : ∀ t < T, side t = side' t) :
    averageDepth join side n T = averageDepth join side' n T := by
  unfold averageDepth
  simp only [afterUpdates_congr join n _ _ T h]

/-- The next side is `b`, and then the sides take turns. -/
noncomputable def turn (b : Bool) : Way :=
  ⟨fun _ => false, if b then 1 else 0, by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩

lemma turn_at {side : ℕ → Bool} (h : ∀ t, side (t + 1) = !side t) (t : ℕ) :
    (turn (side 0)).at t = turn (side t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Way.at_succ', ih, h t]
    unfold turn Way.sw
    cases side t <;> simp

lemma turn_wt (b b' : Bool) : (turn b).wt b' = if b' = b then 1 else 0 := by
  cases b <;> cases b' <;> simp [turn, Way.wt]

/-- Taking turns is one row of sides. -/
lemma avg_turn (x : Bool) {side : ℕ → Bool} (h : ∀ t, side (t + 1) = !side t) (n T : ℕ) :
    avg x (turn (side 0)) n T = averageDepth (joinOf x) side n T := by
  have h1 : ∀ ε : Fin T → Bool, (turn (side 0)).sq ε = if ε = (fun j : Fin T => side j) then 1 else 0 := by
    intro ε
    unfold Way.sq
    simp only [turn_at h, turn_wt, prod_boole, mem_univ, true_implies, funext_iff]
  unfold avg
  simp only [h1, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  exact averageDepth_congr _ fun t ht => by simp [ht]

/-- A fair coin. -/
noncomputable def fair : Way := ⟨fun _ => false, 1 / 2, by norm_num, by norm_num⟩

lemma fair_at (t : ℕ) : fair.at t = fair := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Way.at_succ', ih]
    unfold fair Way.sw
    norm_num

lemma avg_fair (x : Bool) (n T : ℕ) : avg x fair n T = averageDepthCoin (joinOf x) n T := by
  have h1 : ∀ ε : Fin T → Bool, fair.sq ε = 1 / 2 ^ T := by
    intro ε
    unfold Way.sq
    have : ∀ b : Bool, fair.wt b = 1 / 2 := by intro b; cases b <;> norm_num [fair, Way.wt]
    simp only [fair_at, this, prod_const, card_univ, Fintype.card_fin, one_div, inv_pow]
  unfold avg averageDepthCoin
  simp only [h1, ← mul_sum]
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  ring

end Coin

/-- Whether the sides take turns or a fair coin chooses them, the average depth stays of order
`log n`. -/
theorem stays_shallow : StaysShallow := by
  obtain ⟨C1, h1, h2⟩ := Coin.upper_full
  obtain ⟨C2, h3, h4⟩ := Coin.upper_textbook
  refine ⟨1 / 5, max C1 C2, by norm_num, lt_max_of_lt_left h1, ?_⟩
  have key : ∀ (x : Bool) (o : Coin.Way) (n T : ℕ), 2 ≤ n →
      1 / 5 * Real.log n ≤ Coin.avg x o n T ∧ Coin.avg x o n T ≤ max C1 C2 * Real.log n := by
    intro x o n T hn
    have h5 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    refine ⟨Coin.lower x o hn, ?_⟩
    cases x
    · exact (h2 o n T hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h5)
    · exact (h4 o n T hn).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h5)
  have main : ∀ (x : Bool) (n T : ℕ), 2 ≤ n →
      (∀ side : ℕ → Bool, (∀ t, side (t + 1) = !side t) →
        1 / 5 * Real.log n ≤ averageDepth (Coin.joinOf x) side n T ∧
          averageDepth (Coin.joinOf x) side n T ≤ max C1 C2 * Real.log n) ∧
      1 / 5 * Real.log n ≤ averageDepthCoin (Coin.joinOf x) n T ∧
        averageDepthCoin (Coin.joinOf x) n T ≤ max C1 C2 * Real.log n := by
    intro x n T hn
    refine ⟨fun side h => ?_, ?_⟩
    · rw [← Coin.avg_turn x h]; exact key x _ n T hn
    · rw [← Coin.avg_fair]; exact key x _ n T hn
  rintro join (rfl | rfl) n T hn
  · exact main false n T hn
  · exact main true n T hn

/-- After many updates the average depth is smaller than in a fresh tree by a constant factor. -/
theorem gets_shorter : GetsShorter := by
  obtain ⟨N, hN⟩ := Coin.shorter
  refine ⟨N, fun n T hn hT => ⟨fun side h => ?_, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := hN (Coin.turn (side 0)) n T hn hT
    rw [Coin.avg_turn false h] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (Coin.fresh_ge _ _ h1) (by norm_num))
  · obtain ⟨h1, h2⟩ := hN Coin.fair n T hn hT
    rw [Coin.avg_fair] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (Coin.fresh_ge_coin _ h1) (by norm_num))

/-- Eppinger's conjecture. -/
theorem result : Claim := ⟨stays_shallow, gets_shorter⟩
