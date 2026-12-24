import conjectures.hibbard_deletion_coin.Statement
import conjectures.hibbard_deletion_coin.Ages
import conjectures.hibbard_deletion_coin.Start
import conjectures.hibbard_deletion_coin.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The proof of the claim. -/

namespace Coin

open Finset Function

section Grid

variable {n M : ℕ} [NeZero n] [NeZero M]

lemma gone_le_add {P P1 P2 : ℕ → Prop} (h : ∀ x, P x → P1 x ∨ P2 x) (c : Fin n → Fin M)
    (l : List (Fin n × Bool × Fin M)) : gone P c l ≤ gone P1 c l + gone P2 c l := by
  unfold gone; exact_mod_cast cnt_le_add h _ _

lemma gone_zero {P : ℕ → Prop} (c : Fin n → Fin M) (l : List (Fin n × Bool × Fin M))
    (h : ∀ x, x < n + l.length → ¬ P x) : gone P c l = 0 := by
  classical
  unfold gone cnt
  rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
  rintro q - ⟨-, h1, -⟩
  refine h _ ?_ h1
  have := brun_lt (θ := n) (c := ky c) (b := fun k => (k : ℕ)) (fun k => k.2) (l.map gk) q.2
  rwa [List.length_map] at this

/-- The lengths of the windows. -/
def wd (n T k : ℕ) : ℕ := min T ((2 ^ k - 1) * n)

omit [NeZero n] in
lemma wd_succ (T k : ℕ) : wd n T k ≤ wd n T (k + 1) ∧ wd n T (k + 1) ≤ 2 * wd n T k + n := by
  unfold wd
  have h1 : (2 ^ (k + 1) - 1) * n = 2 * ((2 ^ k - 1) * n) + n := by
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le this
    have h2 : 2 ^ (k + 1) = 2 * a + 2 := by rw [pow_succ, ha]; ring
    rw [h2, ha, show 2 * a + 2 - 1 = 2 * a + 1 by omega, show 1 + a - 1 = a by omega]; ring
  rw [h1]
  omega

/-- The pairs with an age in the first `K` windows. -/
lemma windows (hn : 4 * L0 + 4 ≤ n) (hnM : n ≤ M) (T : ℕ) : ∀ K : ℕ,
    av (n := n) (M := M) T (gone fun x => n + (T - wd n T K) ≤ x) ≤ K * (Cwin * n)
  | 0 => by
    have h : av (n := n) (M := M) T (gone fun x => n + (T - wd n T 0) ≤ x) ≤ av T fun _ _ => 0 :=
      av_mono fun c l hl => by
        refine (gone_zero c l fun x hx => ?_).le
        have : wd n T 0 = 0 := by simp [wd]
        rw [this]; omega
    rw [av_const] at h
    simpa using h
  | K + 1 => by
    obtain ⟨h1, h2⟩ := wd_succ (n := n) T K
    have h3 : wd n T (K + 1) ≤ T := min_le_left _ _
    have h4 := window_av hn hnM (T - wd n T (K + 1)) (wd n T (K + 1) - wd n T K) (wd n T K)
      (by omega)
    have e1 : T - wd n T (K + 1) + (wd n T (K + 1) - wd n T K + wd n T K) = T := by omega
    rw [e1] at h4
    have h5 : av (n := n) (M := M) T (gone fun x => n + (T - wd n T (K + 1)) ≤ x) ≤
        av (n := n) (M := M) T (gone fun x => n + (T - wd n T (K + 1)) ≤ x ∧
          x < n + (T - wd n T (K + 1) + (wd n T (K + 1) - wd n T K))) +
        av (n := n) (M := M) T (gone fun x => n + (T - wd n T K) ≤ x) := by
      rw [← av_add]
      refine av_mono fun c l _ => gone_le_add (fun x hx => ?_) c l
      by_cases h : x < n + (T - wd n T (K + 1) + (wd n T (K + 1) - wd n T K))
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr (by omega)
    have h6 := windows hn hnM T K
    push_cast
    linarith

/-- The pairs with an age from the updates. -/
lemma later (hn : 4 * L0 + 4 ≤ n) (hnM : n ≤ M) (T K : ℕ) (hK : n ^ 2 + 1 ≤ 2 ^ K) :
    av (n := n) (M := M) T (gone fun x => n ≤ x) ≤ K * (Cwin * n) + Cold * n := by
  have h1 := windows hn hnM T K
  have hC := Cold_pos
  have h2 : av (n := n) (M := M) T (gone fun x => n ≤ x) ≤
      av (n := n) (M := M) T (gone fun x => n + (T - wd n T K) ≤ x) +
      av (n := n) (M := M) T (gone fun x => n ≤ x ∧ x < n + (T - wd n T K)) := by
    rw [← av_add]
    refine av_mono fun c l _ => gone_le_add (fun x hx => ?_) c l
    by_cases h : x < n + (T - wd n T K)
    · exact Or.inr ⟨hx, h⟩
    · exact Or.inl (by omega)
  have h3 : av (n := n) (M := M) T (gone fun x => n ≤ x ∧ x < n + (T - wd n T K)) ≤ Cold * n := by
    rcases le_total T ((2 ^ K - 1) * n) with h | h
    · have e : wd n T K = T := min_eq_left h
      have h4 : av (n := n) (M := M) T (gone fun x => n ≤ x ∧ x < n + (T - wd n T K)) ≤
          av T fun _ _ => 0 := av_mono fun c l _ => (gone_zero c l fun x _ hx => by omega).le
      rw [av_const] at h4
      exact h4.trans (by positivity)
    · have e : wd n T K = (2 ^ K - 1) * n := min_eq_right h
      have hw : n ^ 3 ≤ wd n T K := by
        rw [e, pow_succ]
        exact Nat.mul_le_mul_right _ (by omega)
      have h4 := old_av hn hnM (T - wd n T K) (wd n T K) hw
      rw [Nat.sub_add_cancel (by rw [e]; exact h)] at h4
      refine le_trans (av_mono fun c l _ => ?_) h4
      have h5 := gone_le_add (P := fun x => n ≤ x ∧ x < n + (T - wd n T K))
        (P1 := fun x => x < n + (T - wd n T K)) (P2 := fun _ => False)
        (fun x hx => Or.inl hx.2) c l
      rwa [gone_zero (P := fun _ => False) c l (fun _ _ h => h), add_zero] at h5
  linarith

end Grid

variable {n T : ℕ}

lemma total_le_add {P P1 P2 : ℕ → Prop} (h : ∀ x, P x → P1 x ∨ P2 x) :
    total n T P ≤ total n T P1 + total n T P2 := by
  unfold total
  simp only [← sum_add_distrib]
  refine sum_le_sum fun σ _ => sum_le_sum fun i _ => sum_le_sum fun ε _ => ?_
  unfold one
  exact_mod_cast cnt_le_add h _ _

/-- The upper bound for large trees. -/
lemma upper_large (hn : 4 * L0 + 4 ≤ n) :
    averageDepth n T ≤ 2 * (1 + Real.log n) + 4 * ((4 * Real.log n + 3) * Cwin + Cold) := by
  have hn1 : 1 ≤ n := by unfold L0 at hn; omega
  haveI : NeZero n := ⟨by omega⟩
  set M := 2 * (n + T) ^ 2 with hM
  haveI : NeZero M := ⟨by positivity⟩
  have hnM : n ≤ M := by rw [hM]; nlinarith [Nat.zero_le T]
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn1
  have hall := all_pos (T := T) hn1
  set K := 2 * Nat.log 2 n + 3 with hK
  have hK1 : n ^ 2 + 1 ≤ 2 ^ K := by
    have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have h2 : 2 ^ K = 2 * (2 ^ (Nat.log 2 n + 1)) ^ 2 := by rw [hK]; ring
    rw [h2]; nlinarith
  have hK2 : (K : ℝ) ≤ 4 * Real.log n + 3 := by
    have h1 : (2 : ℝ) ^ Nat.log 2 n ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have h3 := Real.log_two_gt_d9
    have h4 : (0 : ℝ) ≤ Nat.log 2 n := Nat.cast_nonneg _
    rw [hK]; push_cast; nlinarith
  have h1 := average_le (T := T) hn1
  have h2 : total n T (fun _ => True) ≤ total n T (fun x => x < n) + total n T (fun x => n ≤ x) :=
    total_le_add fun x _ => lt_or_ge x n
  have h3 := total_first n T
  have h4 := total_le (n := n) (T := T) (M := M) le_rfl (fun x => n ≤ x)
  have h5 := later (M := M) hn hnM T K hK1
  unfold av at h5
  have hCw := Cwin_pos
  have h6 : total n T (fun x => n ≤ x) ≤
      all n T * (2 * (((4 * Real.log n + 3) * Cwin + Cold) * n)) := by
    refine h4.trans (mul_le_mul_of_nonneg_left ?_ hall.le)
    have : (K : ℝ) * (Cwin * n) ≤ (4 * Real.log n + 3) * (Cwin * n) :=
      mul_le_mul_of_nonneg_right hK2 (by positivity)
    linarith
  have h7 : 0 < all n T * n := by positivity
  refine le_of_mul_le_mul_right ?_ h7
  linarith

/-- The upper bound for small trees. -/
lemma upper_small (hn : 0 < n) : averageDepth n T ≤ n := by
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  have h7 : 0 < all n T * n := mul_pos (all_pos hn) hnp
  refine le_of_mul_le_mul_right ?_ h7
  rw [average_eq hn]
  refine (treeSum_mono (Φ := fun _ => (n : ℝ) ^ 2) fun t ht => ?_).trans (le_of_eq ?_)
  · have := depth_le_sq t
    rw [ht] at this
    exact_mod_cast this
  · rw [treeSum_const]; ring

lemma lower (hn : 2 ≤ n) : 1 / 5 * Real.log n ≤ averageDepth n T := by
  have hnp : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h7 : 0 < all n T * n := mul_pos (all_pos (by omega)) hnp
  refine le_of_mul_le_mul_right ?_ h7
  rw [average_eq (by omega)]
  refine le_trans (le_of_eq ?_) (treeSum_mono (Ψ := fun _ => (n : ℝ) * (Real.log n / 5))
    fun t ht => ?_)
  · rw [treeSum_const]; ring
  · have := depth_ge (t := t) (by omega)
    rwa [ht] at this

end Coin

/-- With a fair coin for the side of each deletion, the average depth stays of order `log n`. -/
theorem result : Claim := by
  have hCw := Coin.Cwin_pos
  have hCo := Coin.Cold_pos
  refine ⟨1 / 5, 2 * (4 * Coin.L0 + 4 : ℕ) + (6 + 28 * Coin.Cwin + 4 * Coin.Cold), by norm_num,
    by positivity, fun n T hn => ⟨Coin.lower hn, ?_⟩⟩
  have h1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 1 / 2 ≤ Real.log n := by
    have := Real.log_two_gt_d9
    have := Real.log_le_log (by norm_num) h1
    linarith
  rcases le_total (4 * Coin.L0 + 4) n with h | h
  · refine (Coin.upper_large h).trans ?_
    have h3 : 1 ≤ Real.log n := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have h4 : (4 : ℝ) ≤ n := by exact_mod_cast (by unfold Coin.L0 at h; omega : 4 ≤ n)
      have := Real.exp_one_lt_d9
      linarith
    have h5 : (0 : ℝ) ≤ (4 * Coin.L0 + 4 : ℕ) := Nat.cast_nonneg _
    nlinarith [mul_nonneg h5 (by linarith : 0 ≤ Real.log n), mul_nonneg hCw.le (sub_nonneg.2 h3),
      mul_nonneg hCo.le (sub_nonneg.2 h3)]
  · refine (Coin.upper_small (by omega)).trans ?_
    have h3 : (n : ℝ) ≤ (4 * Coin.L0 + 4 : ℕ) := by exact_mod_cast h
    have h4 : 0 ≤ (6 + 28 * Coin.Cwin + 4 * Coin.Cold) * Real.log n := by positivity
    nlinarith
