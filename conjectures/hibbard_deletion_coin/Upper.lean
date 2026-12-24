import conjectures.hibbard_deletion_coin.Statement
import conjectures.hibbard_deletion_coin.FirstT
import conjectures.hibbard_deletion_coin.Start
import conjectures.hibbard_deletion_coin.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! From the averages in the grid to the depth, for both rules: `tb = false` is the first rule,
`tb = true` the textbook. -/

namespace Coin

open Finset Function

section Grid

variable {n M : ℕ} [NeZero n] [NeZero M] {tb : Bool}

lemma gone_le_add {P P1 P2 : ℕ → Prop} (h : ∀ y, P y → P1 y ∨ P2 y) (c : Fin n → Fin M)
    (l : List (Fin n × Bool × Fin M)) : gone tb P c l ≤ gone tb P1 c l + gone tb P2 c l := by
  unfold gone; exact_mod_cast cnt_le_add h _ _

lemma gone_zero {P : ℕ → Prop} (c : Fin n → Fin M) (l : List (Fin n × Bool × Fin M))
    (h : ∀ y, y < n + l.length → ¬ P y) : gone tb P c l = 0 := by
  classical
  unfold gone cnt
  rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
  rintro q - ⟨-, h1, -⟩
  refine h _ ?_ h1
  have := runS_lt tb (θ := n) (c := ky c) (b := fun k => (k : ℕ)) (fun k => k.2) (l.map gk) q.2
  rwa [List.length_map] at this

/-- What is known of the pairs with an age from the updates. -/
structure Later (n M : ℕ) [NeZero n] [NeZero M] (tb : Bool) (A B : ℝ) : Prop where
  posA : 0 ≤ A
  posB : 0 ≤ B
  window : ∀ (o : Way) (t m w : ℕ), m ≤ w + n → av (n := n) (M := M) o (t + (m + w))
    (gone tb fun y => n + t ≤ y ∧ y < n + (t + m)) ≤ A * n
  old : ∀ (o : Way) (t w : ℕ), n ^ 3 ≤ w → av (n := n) (M := M) o (t + w) (gone tb fun y => y < n + t) ≤ B * n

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
lemma windows {A B : ℝ} (H : Later n M tb A B) (o : Way) (T : ℕ) : ∀ K : ℕ,
    av (n := n) (M := M) o T (gone tb fun x => n + (T - wd n T K) ≤ x) ≤ K * (A * n)
  | 0 => by
    have h : av (n := n) (M := M) o T (gone tb fun x => n + (T - wd n T 0) ≤ x) ≤ av o T fun _ _ => 0 :=
      av_mono fun c l hl => by
        refine (gone_zero c l fun x hx => ?_).le
        have : wd n T 0 = 0 := by simp [wd]
        rw [this]; omega
    rw [av_const] at h
    simpa using h
  | K + 1 => by
    obtain ⟨h1, h2⟩ := wd_succ (n := n) T K
    have h3 : wd n T (K + 1) ≤ T := min_le_left _ _
    have h4 := H.window o (T - wd n T (K + 1)) (wd n T (K + 1) - wd n T K) (wd n T K)
      (by omega)
    have e1 : T - wd n T (K + 1) + (wd n T (K + 1) - wd n T K + wd n T K) = T := by omega
    rw [e1] at h4
    have h5 : av (n := n) (M := M) o T (gone tb fun x => n + (T - wd n T (K + 1)) ≤ x) ≤
        av (n := n) (M := M) o T (gone tb fun x => n + (T - wd n T (K + 1)) ≤ x ∧
          x < n + (T - wd n T (K + 1) + (wd n T (K + 1) - wd n T K))) +
        av (n := n) (M := M) o T (gone tb fun x => n + (T - wd n T K) ≤ x) := by
      rw [← av_add]
      refine av_mono fun c l _ => gone_le_add (fun x hx => ?_) c l
      by_cases h : x < n + (T - wd n T (K + 1) + (wd n T (K + 1) - wd n T K))
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr (by omega)
    have h6 := windows H o T K
    push_cast
    linarith

/-- The pairs with an age from the updates. -/
lemma later {A B : ℝ} (H : Later n M tb A B) (o : Way) (T K : ℕ) (hK : n ^ 2 + 1 ≤ 2 ^ K) :
    av (n := n) (M := M) o T (gone tb fun x => n ≤ x) ≤ K * (A * n) + B * n := by
  have h1 := windows H o T K
  have hC := H.posB
  have h2 : av (n := n) (M := M) o T (gone tb fun x => n ≤ x) ≤
      av (n := n) (M := M) o T (gone tb fun x => n + (T - wd n T K) ≤ x) +
      av (n := n) (M := M) o T (gone tb fun x => n ≤ x ∧ x < n + (T - wd n T K)) := by
    rw [← av_add]
    refine av_mono fun c l _ => gone_le_add (fun x hx => ?_) c l
    by_cases h : x < n + (T - wd n T K)
    · exact Or.inr ⟨hx, h⟩
    · exact Or.inl (by omega)
  have h3 : av (n := n) (M := M) o T (gone tb fun x => n ≤ x ∧ x < n + (T - wd n T K)) ≤ B * n := by
    rcases le_total T ((2 ^ K - 1) * n) with h | h
    · have e : wd n T K = T := min_eq_left h
      have h4 : av (n := n) (M := M) o T (gone tb fun x => n ≤ x ∧ x < n + (T - wd n T K)) ≤
          av o T fun _ _ => 0 := av_mono fun c l _ => (gone_zero c l fun x _ hx => by omega).le
      rw [av_const] at h4
      exact h4.trans (by positivity)
    · have e : wd n T K = (2 ^ K - 1) * n := min_eq_right h
      have hw : n ^ 3 ≤ wd n T K := by
        rw [e, pow_succ]
        exact Nat.mul_le_mul_right _ (by omega)
      have h4 := H.old o (T - wd n T K) (wd n T K) hw
      rw [Nat.sub_add_cancel (by rw [e]; exact h)] at h4
      refine le_trans (av_mono fun c l _ => ?_) h4
      have h5 := gone_le_add (tb := tb) (P := fun x => n ≤ x ∧ x < n + (T - wd n T K))
        (P1 := fun x => x < n + (T - wd n T K)) (P2 := fun _ => False)
        (fun x hx => Or.inl hx.2) c l
      rwa [gone_zero (P := fun _ => False) c l (fun _ _ h => h), add_zero] at h5
  linarith

end Grid

variable {n T : ℕ}

lemma total_le_add (tb : Bool) (o : Way) {P P1 P2 : ℕ → Prop} (h : ∀ x, P x → P1 x ∨ P2 x) :
    total tb o n T P ≤ total tb o n T P1 + total tb o n T P2 := by
  unfold total
  simp only [← sum_add_distrib]
  refine sum_le_sum fun σ _ => sum_le_sum fun i _ => sum_le_sum fun ε _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (o.sq_nonneg ε)
  unfold one
  exact_mod_cast cnt_le_add h _ _

lemma log_two_le (hn : 1 ≤ n) : (Nat.log 2 n : ℝ) ≤ 2 * Real.log n := by
  have h1 : (2 : ℝ) ^ Nat.log 2 n ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  have h3 := Real.log_two_gt_d9
  have h4 : (0 : ℝ) ≤ Nat.log 2 n := Nat.cast_nonneg _
  nlinarith

/-- The upper bound for large trees. -/
lemma upper_large (tb : Bool) (o : Way) (hn : 2 ≤ n) {A B F : ℝ}
    (hF : ∀ o, total tb o n T (fun x => x < n) ≤ all n T * (n * F))
    (H : ∀ (M : ℕ) [NeZero n] [NeZero M], n + 1 ≤ M → Later n M tb A B) :
    avg tb o n T ≤ 2 * F + 4 * ((4 * Real.log n + 3) * A + B) := by
  have hn1 : 1 ≤ n := by omega
  haveI : NeZero n := ⟨by omega⟩
  set M := 2 * (n + T) ^ 2 with hM
  haveI : NeZero M := ⟨by positivity⟩
  have hnM : n + 1 ≤ M := by rw [hM]; nlinarith [Nat.zero_le T]
  have H := H M hnM
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn1
  have hall := all_pos (T := T) hn1
  set K := 2 * Nat.log 2 n + 3 with hK
  have hK1 : n ^ 2 + 1 ≤ 2 ^ K := by
    have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have h2 : 2 ^ K = 2 * (2 ^ (Nat.log 2 n + 1)) ^ 2 := by rw [hK]; ring
    rw [h2]; nlinarith
  have hK2 : (K : ℝ) ≤ 4 * Real.log n + 3 := by
    have := log_two_le hn1
    rw [hK]; push_cast; linarith
  have h1 := average_le (T := T) tb o hn1
  have hCw := H.posA
  have h2 : ∀ o : Way, total tb o n T (fun _ => True) ≤ all n T * (n * F) +
      all n T * (2 * (((4 * Real.log n + 3) * A + B) * n)) := by
    intro o
    have h4 := total_le (n := n) (T := T) (M := M) le_rfl tb o (fun x => n ≤ x)
    have h5 := later (M := M) H o T K hK1
    unfold av at h5
    refine (total_le_add tb o fun x _ => lt_or_ge x n).trans (add_le_add (hF o) ?_)
    refine h4.trans (mul_le_mul_of_nonneg_left ?_ hall.le)
    have : (K : ℝ) * (A * n) ≤ (4 * Real.log n + 3) * (A * n) :=
      mul_le_mul_of_nonneg_right hK2 (by positivity)
    linarith
  have h7 : 0 < all n T * n := by positivity
  refine le_of_mul_le_mul_right ?_ h7
  linarith [h2 o, h2 o.sw]

/-- The upper bound for small trees. -/
lemma upper_small (tb : Bool) (o : Way) (hn : 0 < n) : avg tb o n T ≤ n := by
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  have h7 : 0 < all n T * n := mul_pos (all_pos hn) hnp
  refine le_of_mul_le_mul_right ?_ h7
  rw [average_eq tb o hn]
  refine (treeSum_mono tb o (Φ := fun _ => (n : ℝ) ^ 2) fun t ht => ?_).trans (le_of_eq ?_)
  · have := depth_le_sq t
    rw [ht] at this
    exact_mod_cast this
  · rw [treeSum_const]; ring

lemma lower (tb : Bool) (o : Way) (hn : 2 ≤ n) : 1 / 5 * Real.log n ≤ avg tb o n T := by
  have hnp : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h7 : 0 < all n T * n := mul_pos (all_pos (by omega)) hnp
  refine le_of_mul_le_mul_right ?_ h7
  rw [average_eq tb o (by omega)]
  refine le_trans (le_of_eq ?_) (treeSum_mono tb o (Ψ := fun _ => (n : ℝ) * (Real.log n / 5))
    fun t ht => ?_)
  · rw [treeSum_const]; ring
  · have := depth_ge (t := t) (by omega)
    rwa [ht] at this

/-- Bounds for large trees give a bound for all trees. -/
lemma upper_all (tb : Bool) {N : ℕ} {F0 F1 A B : ℝ} (hF0 : 0 ≤ F0) (hF1 : 0 ≤ F1) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hF : ∀ (o : Way) (n T : ℕ), 2 ≤ n → N ≤ n →
      total tb o n T (fun x => x < n) ≤ all n T * (n * (F0 + F1 * Real.log n)))
    (H : ∀ (n M : ℕ) [NeZero n] [NeZero M], N ≤ n → n + 1 ≤ M → Later n M tb A B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (o : Way) (n T : ℕ), 2 ≤ n → avg tb o n T ≤ C * Real.log n := by
  refine ⟨2 * N + (4 * F0 + 2 * F1 + 40 * A + 8 * B + 1), by positivity, fun o n T hn => ?_⟩
  have h1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 1 / 2 ≤ Real.log n := by
    have := Real.log_two_gt_d9
    have := Real.log_le_log (by norm_num) h1
    linarith
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  rcases le_total N n with h | h
  · refine (upper_large tb o hn (fun o => hF o n T hn h) fun M _ _ hM => H n M h hM).trans ?_
    nlinarith [mul_nonneg hN (by linarith : 0 ≤ Real.log n), mul_nonneg hA (sub_nonneg.2 h2),
      mul_nonneg hB (sub_nonneg.2 h2), mul_nonneg hF0 (sub_nonneg.2 h2)]
  · refine (upper_small tb o (by omega)).trans ?_
    have h3 : (n : ℝ) ≤ N := by exact_mod_cast h
    have h4 : 0 ≤ (4 * F0 + 2 * F1 + 40 * A + 8 * B + 1) * Real.log n := by positivity
    nlinarith

end Coin
