import conjectures.meir_moser_squares.Share
import conjectures.meir_moser_squares.Window
import conjectures.meir_moser_squares.Potential

/-!
One stage, the counting part: which rows get which labels, and how much width of gaps falls in each window.
-/

namespace MeirMoser

open Finset

/-- The width `1/n` if the gap `g` is in the window of the label bin `K`. -/
noncomputable def wd (K : ℕ) (g : ℝ) (n : ℕ) : ℝ := if b (K - 3) < g ∧ g ≤ b (K - 19) then 1 / (n : ℝ) else 0

theorem wd_nonneg (K g n) : 0 ≤ wd K g n := by unfold wd; split_ifs <;> positivity

/-- The bound for the width of all gaps of one stage in the window of `K`. -/
noncomputable def win (q q' K : ℕ) : ℝ :=
  (∑ k ∈ Ico q q', gk k K) / 16 + gk q K + gk (q' - 1) K +
    if 36864 / (q' : ℝ) ^ 4 < b (K - 19) ∧ b (K - 3) < 245760 / ((q : ℝ) - 19) ^ 4 then 800 * b q else 0

theorem sum_bins {q q' : ℕ} (h : q ≤ q') (f : ℕ → ℝ) :
    ∑ n ∈ Ico (L q) (L q'), f n = ∑ k ∈ Ico q q', ∑ n ∈ Ico (L k) (L (k + 1)), f n := by
  induction q', h using Nat.le_induction with
  | base => simp
  | succ K h ih => rw [sum_Ico_succ_top h, ← ih, sum_Ico_consecutive _ (L_mono h) (L_mono (Nat.le_succ K))]

theorem in_bin {k n w : ℕ} (h1 : L k ≤ n) (h2 : n < L (k + 1)) : (L w ≤ n ↔ w ≤ k) ∧ (n < L w ↔ k < w) := by
  have a : L w ≤ n ↔ w ≤ k := by
    constructor
    · intro h; by_contra hc; exact absurd (h.trans_lt (h2.trans_le (L_mono (by omega)))) (lt_irrefl _)
    · intro h; exact (L_mono h).trans h1
  exact ⟨a, by rw [← not_le, a, not_le]⟩

theorem sum_ind {ι : Type*} [DecidableEq ι] (s : Finset ι) (i0 : ι) {c t : ℝ} (hc : 0 ≤ c) (h : c ≤ t) :
    ∑ i ∈ s, |if i = i0 then c else 0| ≤ t := by
  have : ∀ i, |if i = i0 then c else 0| = if i = i0 then c else 0 := fun i => by split_ifs <;> simp [hc]
  simp only [this, sum_ite_eq']
  split_ifs
  · exact h
  · exact hc.trans h

theorem sum_window {K : ℕ} (hK : 20 ≤ K) {g : ℝ} (hg : 0 < g) (n : ℕ) :
    ∑ e ∈ Ico (K - 19) (K - 3), (if (Sum.inl e : ℕ ⊕ ℕ) = Sum.inl (bin g) then 1 / (n : ℝ) else 0) = wd K g n := by
  simp only [Sum.inl.injEq, sum_ite_eq', mem_Ico, le_bin hg (show 1 ≤ K - 19 by omega), bin_lt hg (show 1 ≤ K - 3 by omega), wd]
  by_cases h : b (K - 3) < g ∧ g ≤ b (K - 19)
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (fun h2 => h h2.symm)]

set_option maxHeartbeats 1000000 in
theorem round {q q' : ℕ} (hq : 2 ^ 15 ≤ q) (hqq : q < q') {I : Type*} [Fintype I] (H : I → ℝ) (m : I → ℕ)
    (hH : ∀ x, 0 < H x) (hj1 : ∀ x, q ≤ bin (H x) + 19) (hj2 : ∀ x, bin (H x) + 4 < q')
    (hcap : ∀ k, q ≤ k → k < q' → ∑ x, load q k (H x) (m x) ≤ 0.992) :
    ∃ (F : I → Finset ℕ) (h : ℕ → ℕ), (∀ x, F x ⊆ Ico (L (max (bin (H x) + 4) q)) (min (L (bin (H x) + 20)) (L q'))) ∧
      (Pairwise fun x y => Disjoint (F x) (F y)) ∧ (∀ x, #(F x) ≤ m x) ∧ (∀ x, bin (H x) + 20 ≤ q' → #(F x) = m x) ∧
      (∀ n, h n < 16) ∧
      (∀ K, q' ≤ K → ∑ x, ∑ n ∈ F x, wd K (H x - 1 / n) n +
        ∑ n ∈ Ico (L q) (L q') with ∀ x, n ∉ F x, wd K (b (bin (1 / (n : ℝ)) - 4 - h n) - 1 / n) n ≤ win q q' K) ∧
      (∀ K, q' ≤ K → ∑ x, load q' K (H x) (m x - #(F x)) ≤ ∑ x, load q K (H x) (m x) +
        if K < q' + 15 then 1030000 / (q' : ℝ) ^ 2 else 0) := by
  classical
  have hq1 : 1 ≤ q := by omega
  have ht : 0 < b q := b_pos hq1
  let j : I → ℕ := fun x => bin (H x)
  let u : I → ℕ := fun x => max (j x + 4) q
  let v : I → ℕ := fun x => j x + 20
  have hjx1 : ∀ x, q ≤ j x + 19 := hj1
  have hjx2 : ∀ x, j x + 4 < q' := hj2
  let ω : I → ℝ := fun x => (m x : ℝ) / ((L (v x) - L (u x) : ℕ) : ℝ)
  have hω : ∀ x, 0 ≤ ω x := fun x => by simp only [ω]; positivity
  have hload : ∀ k x, load q k (H x) (m x) = if u x ≤ k ∧ k < v x then ω x else 0 := fun k x => by
    have h1 := hjx1 x
    rw [load, cnt_eq (show max (bin (H x) + 4) q ≤ bin (H x) + 20 by simp only [j] at h1; omega)]
  have huv : ∀ x, L (u x) < L (v x) := fun x => by
    have h1 := hjx1 x
    have h2 := cnt_pos (q := q) (j := j x) (by omega) (by omega)
    rw [cnt] at h2
    exact_mod_cast (sub_pos.1 h2)
  have hbin : ∀ n ∈ Ico (L q) (L q'), ∃ k, q ≤ k ∧ k < q' ∧ L k ≤ n ∧ n < L (k + 1) := fun n hn => ⟨_, (groups hq).1 n hn⟩
  have hn1 : ∀ n ∈ Ico (L q) (L q'), 1 ≤ n ∧ 1 / (n : ℝ) ≤ b q := fun n hn => by
    have h1 : 1 ≤ n := (L_pos hq1).trans (mem_Ico.1 hn).1
    exact ⟨h1, (L_le hq1 h1).1 (mem_Ico.1 hn).1⟩
  let V : I → ℕ → ℕ ⊕ ℕ → ℝ := fun x n i => if i = Sum.inl (bin (H x - 1 / n)) then 1 / (n : ℝ) else 0
  let Vd : I → ℕ ⊕ ℕ → ℝ := fun x i => if i = Sum.inr (j x) then b q else 0
  let U : ℕ → ℕ → ℕ ⊕ ℕ → ℝ := fun n d i => if i = Sum.inl (bin (b (bin (1 / (n : ℝ)) - 4 - d) - 1 / n)) then 1 / (n : ℝ) else 0
  have hif : ∀ x n k, L k ≤ n → n < L (k + 1) → ((L (u x) ≤ n ∧ n < L (v x)) ↔ (u x ≤ k ∧ k < v x)) := fun x n k h1 h2 => by
    rw [(in_bin h1 h2).1, (in_bin h1 h2).2]
  have hld : ∀ n k, L k ≤ n → n < L (k + 1) → (∑ x, if L (u x) ≤ n ∧ n < L (v x) then ω x else 0) = ∑ x, load q k (H x) (m x) :=
    fun n k h1 h2 => sum_congr rfl fun x _ => by rw [hload]; simp only [hif x n k h1 h2]
  obtain ⟨F, h, f1, f2, f3, f4, f5, f6⟩ := share (q' := q') hq m u v (fun x => le_max_right _ _) (fun x => max_le (hjx2 x).le hqq.le) huv
    (fun n hn => by
      obtain ⟨k, k1, k2, k3, k4⟩ := hbin n hn
      exact (hld n k k3 k4).le.trans (hcap k k1 k2)) ht V Vd U
    (fun x n hn s => sum_ind s _ (by positivity) (hn1 n hn).2) (fun x s => sum_ind s _ ht.le le_rfl)
    (fun n hn d _ s => sum_ind s _ (by positivity) (hn1 n hn).2)
  have f4' : ∀ x, bin (H x) + 20 ≤ q' → #(F x) = m x := fun x hx => f4 x (L_mono hx)
  refine ⟨F, h, f1, f2, f3, f4', f5, fun K hK => ?_, fun K hK => ?_⟩
  · -- the gaps
    have hK20 : 20 ≤ K := by omega
    have g1 : ∀ x, ∀ n ∈ Ico (L (u x)) (min (L (v x)) (L q')), 0 < H x - 1 / (n : ℝ) := fun x n hn => by
      obtain ⟨a1, a2⟩ := mem_Ico.1 hn
      have h0 : L (j x + 4) ≤ L (u x) := L_mono (le_max_left _ _)
      have a3 : 1 ≤ n := (L_pos (by omega)).trans (h0.trans a1)
      have a4 := (L_le (by omega) a3).1 (h0.trans a1)
      have a5 : b (j x + 4) < b (j x + 1) := b_lt (by omega) (by omega)
      have a6 := b_bin_lt (hH x)
      simp only [j] at a4 a5
      linarith
    have g2 : ∀ n ∈ Ico (L q) (L q'), ∀ d < 16, 0 < b (bin (1 / (n : ℝ)) - 4 - d) - 1 / (n : ℝ) := fun n hn d hd => by
      obtain ⟨k, k1, k2, k3, k4⟩ := hbin n hn
      rw [bin_label (by omega) k3 k4]
      have a1 : b k < b (k - 4 - d) := b_lt (by omega) (by omega)
      have a2 := (L_le (by omega) (hn1 n hn).1).1 k3
      linarith
    have hx1 : ∀ e, ((∑ x, (((m x : ℝ) - #(F x)) * Vd x (Sum.inl e) + ∑ n ∈ F x, V x n (Sum.inl e))) +
        ∑ n ∈ Ico (L q) (L q') with ∀ x, n ∉ F x, U n (h n) (Sum.inl e)) ≤
        (∑ x, ω x * (((L (v x) - L q' : ℕ) : ℝ) * Vd x (Sum.inl e) + ∑ n ∈ Ico (L (u x)) (min (L (v x)) (L q')), V x n (Sum.inl e)) +
            ∑ n ∈ Ico (L q) (L q'), (1 - ∑ x, (if L (u x) ≤ n ∧ n < L (v x) then ω x else 0)) *
              ((∑ d ∈ range 16, U n d (Sum.inl e)) / 16)) + 50 * b q := fun e => by
      have := (abs_le.1 (f6 (Sum.inl e))).2
      linarith
    have hx2 := sum_le_sum fun e (_ : e ∈ Ico (K - 19) (K - 3)) => hx1 e
    have hVd0 : ∀ x e, Vd x (Sum.inl e) = 0 := fun x e => ite_eq_right (fun h => nomatch h)
    simp only [hVd0, mul_zero, zero_add] at hx2
    have w1 : ∀ x, ∀ n ∈ Ico (L (u x)) (min (L (v x)) (L q')), ∑ e ∈ Ico (K - 19) (K - 3), V x n (Sum.inl e) = wd K (H x - 1 / n) n :=
      fun x n hn => sum_window hK20 (g1 x n hn) n
    have w2 : ∀ n ∈ Ico (L q) (L q'), ∀ d < 16, ∑ e ∈ Ico (K - 19) (K - 3), U n d (Sum.inl e) =
        wd K (b (bin (1 / (n : ℝ)) - 4 - d) - 1 / n) n := fun n hn d hd => sum_window hK20 (g2 n hn d hd) n
    have l1 : ∑ e ∈ Ico (K - 19) (K - 3), (∑ x, ∑ n ∈ F x, V x n (Sum.inl e) + ∑ n ∈ Ico (L q) (L q') with ∀ x, n ∉ F x, U n (h n) (Sum.inl e)) =
        ∑ x, ∑ n ∈ F x, wd K (H x - 1 / n) n +
        ∑ n ∈ Ico (L q) (L q') with ∀ x, n ∉ F x, wd K (b (bin (1 / (n : ℝ)) - 4 - h n) - 1 / n) n := by
      rw [sum_add_distrib, sum_comm, sum_comm (s := Ico (K - 19) (K - 3))]
      congr 1
      · refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun n hn => w1 x n (f1 x hn)
      · exact sum_congr rfl fun n hn => w2 n (mem_filter.1 hn).1 _ (f5 n)
    have l2 : ∑ e ∈ Ico (K - 19) (K - 3), ((∑ x, ω x * ∑ n ∈ Ico (L (u x)) (min (L (v x)) (L q')), V x n (Sum.inl e) +
            ∑ n ∈ Ico (L q) (L q'), (1 - ∑ x, (if L (u x) ≤ n ∧ n < L (v x) then ω x else 0)) *
              ((∑ d ∈ range 16, U n d (Sum.inl e)) / 16)) + 50 * b q) =
        ∑ x, ω x * ∑ n ∈ Ico (L (u x)) (min (L (v x)) (L q')), wd K (H x - 1 / n) n +
          ∑ n ∈ Ico (L q) (L q'), (1 - ∑ x, (if L (u x) ≤ n ∧ n < L (v x) then ω x else 0)) *
              ((∑ d ∈ range 16, wd K (b (bin (1 / (n : ℝ)) - 4 - d) - 1 / n) n) / 16) + 800 * b q := by
      rw [sum_add_distrib, sum_add_distrib, sum_comm, sum_comm (s := Ico (K - 19) (K - 3)) (t := Ico (L q) (L q'))]
      congr 1
      · congr 1
        · refine sum_congr rfl fun x _ => ?_
          rw [← mul_sum, sum_comm]
          congr 1
          exact sum_congr rfl fun n hn => w1 x n hn
        · refine sum_congr rfl fun n hn => ?_
          rw [← mul_sum, ← sum_div, sum_comm]
          congr 2
          exact sum_congr rfl fun d hd => w2 n hn d (mem_range.1 hd)
      · rw [sum_const, Nat.card_Ico, show K - 3 - (K - 19) = 16 by omega]; norm_num; ring
    rw [l1, l2] at hx2
    -- one row
    have hgk := fun k (hk : q ≤ k) => gk_nonneg (k := k) (K := K) (by omega) hK20
    have r1 : ∀ x k, j x + 4 ≤ k → k < j x + 20 → ∀ S ⊆ Ico (L (u x)) (min (L (v x)) (L q')), ∑ n ∈ S, wd K (H x - 1 / n) n ≤ gk k K :=
      fun x k k1 k2 S hS => row_window (j := j x) (hH x) rfl (by have := hjx1 x; omega) hK20 k1 k2 S (hS.trans (Ico_subset_Ico (L_mono (le_max_left _ _)) (min_le_left _ _)))
    have r2 : ∀ x, ∑ n ∈ Ico (L (u x)) (min (L (v x)) (L q')), wd K (H x - 1 / n) n ≤
        (∑ k ∈ Ico q q', if u x ≤ k ∧ k < v x then gk k K else 0) / 16 + (if j x + 4 < q then gk q K else 0) +
          (if q' < j x + 20 then gk (q' - 1) K else 0) := fun x => by
      have hjx := hjx1 x
      have hjy := hjx2 x
      have p1 : 0 ≤ ∑ k ∈ Ico q q', (if u x ≤ k ∧ k < v x then gk k K else 0) := sum_nonneg fun k hk => by
        split_ifs
        · exact hgk k (mem_Ico.1 hk).1
        · exact le_rfl
      by_cases c1 : j x + 4 < q
      · rw [ite_eq_left c1]
        have := r1 x q c1.le (by omega) _ (subset_refl _)
        have : 0 ≤ (if q' < j x + 20 then gk (q' - 1) K else 0) := by split_ifs
                                                                      · exact hgk _ (by omega)
                                                                      · exact le_rfl
        linarith
      · by_cases c2 : q' < j x + 20
        · rw [ite_eq_right c1, ite_eq_left c2]
          have := r1 x (q' - 1) (by omega) (by omega) _ (subset_refl _)
          linarith
        · rw [ite_eq_right c1, ite_eq_right c2, ← sum_filter]
          have e : (Ico q q').filter (fun k => u x ≤ k ∧ k < v x) = Ico (j x + 4) (j x + 20) := by
            ext k; simp only [mem_filter, mem_Ico, u, v]; omega
          rw [e]
          have := card_nsmul_le_sum (Ico (j x + 4) (j x + 20)) (fun k => gk k K) _ (fun k hk => r1 x k (mem_Ico.1 hk).1 (mem_Ico.1 hk).2 _ (subset_refl _))
          rw [Nat.card_Ico, show j x + 20 - (j x + 4) = 16 by omega, nsmul_eq_mul] at this
          push_cast at this
          linarith
    have cap' : ∀ k, q ≤ k → k < q' → ∑ x, (if u x ≤ k ∧ k < v x then ω x else 0) ≤ 1 := fun k k1 k2 => by
      have := hcap k k1 k2
      simp only [hload] at this
      linarith
    have r3 : ∑ x, ω x * ∑ n ∈ Ico (L (u x)) (min (L (v x)) (L q')), wd K (H x - 1 / n) n ≤
        (∑ k ∈ Ico q q', (∑ x, if u x ≤ k ∧ k < v x then ω x else 0) * gk k K) / 16 + gk q K + gk (q' - 1) K := by
      refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (r2 x) (hω x)).trans ?_
      simp only [mul_add, sum_add_distrib]
      refine add_le_add (add_le_add (le_of_eq ?_) ?_) ?_
      · simp only [mul_div_assoc', ← sum_div, mul_sum, sum_mul]
        congr 1
        rw [sum_comm]
        exact sum_congr rfl fun k _ => sum_congr rfl fun x _ => by split_ifs <;> ring
      · calc _ ≤ ∑ x, (if u x ≤ q ∧ q < v x then ω x else 0) * gk q K := by
              refine sum_le_sum fun x _ => ?_
              have hjx := hjx1 x
              by_cases c1 : j x + 4 < q
              · rw [ite_eq_left c1, ite_eq_left (by simp only [u, v]; omega)]
              · rw [ite_eq_right c1, mul_zero]
                refine mul_nonneg ?_ (hgk q le_rfl)
                split_ifs
                · exact hω x
                · exact le_rfl
          _ ≤ 1 * gk q K := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (cap' q le_rfl hqq) (hgk q le_rfl)
          _ = _ := one_mul _
      · calc _ ≤ ∑ x, (if u x ≤ q' - 1 ∧ q' - 1 < v x then ω x else 0) * gk (q' - 1) K := by
              refine sum_le_sum fun x _ => ?_
              have hjx := hjx2 x
              by_cases c1 : q' < j x + 20
              · rw [ite_eq_left c1, ite_eq_left (by simp only [u, v]; omega)]
              · rw [ite_eq_right c1, mul_zero]
                refine mul_nonneg ?_ (hgk _ (by omega))
                split_ifs
                · exact hω x
                · exact le_rfl
          _ ≤ 1 * gk (q' - 1) K := by
              rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (cap' _ (by omega) (by omega)) (hgk _ (by omega))
          _ = _ := one_mul _
    have r4 : ∑ n ∈ Ico (L q) (L q'), (1 - ∑ x, (if L (u x) ≤ n ∧ n < L (v x) then ω x else 0)) *
              ((∑ d ∈ range 16, wd K (b (bin (1 / (n : ℝ)) - 4 - d) - 1 / n) n) / 16) ≤
        ∑ k ∈ Ico q q', (1 - ∑ x, if u x ≤ k ∧ k < v x then ω x else 0) * (gk k K / 16) := by
      rw [sum_bins hqq.le]
      refine sum_le_sum fun k hk => ?_
      obtain ⟨k1, k2⟩ := mem_Ico.1 hk
      have e : ∀ n ∈ Ico (L k) (L (k + 1)), (1 - ∑ x, (if L (u x) ≤ n ∧ n < L (v x) then ω x else 0)) *
              ((∑ d ∈ range 16, wd K (b (bin (1 / (n : ℝ)) - 4 - d) - 1 / n) n) / 16) =
          (1 - ∑ x, if u x ≤ k ∧ k < v x then ω x else 0) * ((∑ d ∈ range 16, wd K (b (k - 4 - d) - 1 / n) n) / 16) := fun n hn => by
        obtain ⟨a1, a2⟩ := mem_Ico.1 hn
        rw [bin_label (by omega) a1 a2]
        simp only [hif _ n k a1 a2]
      rw [sum_congr rfl e, ← mul_sum, ← sum_div]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith [cap' k k1 k2])
      exact div_le_div_of_nonneg_right (default_window (by omega) hK20) (by norm_num)
    have r5 : (∑ k ∈ Ico q q', (∑ x, if u x ≤ k ∧ k < v x then ω x else 0) * gk k K) / 16 +
        ∑ k ∈ Ico q q', (1 - ∑ x, if u x ≤ k ∧ k < v x then ω x else 0) * (gk k K / 16) = (∑ k ∈ Ico q q', gk k K) / 16 := by
      rw [sum_div, sum_div, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by ring
    rw [win]
    by_cases hreach : 36864 / (q' : ℝ) ^ 4 < b (K - 19) ∧ b (K - 3) < 245760 / ((q : ℝ) - 19) ^ 4
    · rw [ite_eq_left hreach]; linarith
    · rw [ite_eq_right hreach]
      have z1 : ∀ k, q ≤ k → k < q' → gk k K = 0 := fun k k1 k2 => by
        rw [gk]
        refine ite_eq_right fun hc => hreach ⟨?_, ?_⟩
        · refine lt_of_le_of_lt ?_ hc.1
          have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
          have : (k : ℝ) ≤ q' := by exact_mod_cast k2.le
          gcongr
        · refine hc.2.trans_le ?_
          have h1 : (19 : ℝ) < q := by exact_mod_cast (by omega : 19 < q)
          have h2 : (q : ℝ) ≤ k := by exact_mod_cast k1
          have h3 : (0 : ℝ) < q - 19 := by linarith
          gcongr
      rw [z1 q le_rfl hqq, z1 (q' - 1) (by omega) (by omega), sum_eq_zero fun k hk => z1 k (mem_Ico.1 hk).1 (mem_Ico.1 hk).2]
      refine le_of_eq ?_
      rw [sum_eq_zero, sum_eq_zero]
      · norm_num
      · intro n hn
        have hn0 := (mem_filter.1 hn).1
        obtain ⟨k, k1, k2, k3, k4⟩ := hbin n hn0
        have h1 := default_window (k := k) (K := K) (by omega) hK20
        rw [z1 k k1 k2] at h1
        have h2 : ∑ d ∈ range 16, wd K (b (k - 4 - d) - 1 / n) n ≤ 0 :=
          (single_le_sum (f := fun n : ℕ => ∑ d ∈ range 16, wd K (b (k - 4 - d) - 1 / n) n) (fun _ _ => sum_nonneg fun _ _ => wd_nonneg _ _ _)
            (mem_Ico.2 ⟨k3, k4⟩)).trans h1
        have h3 := (single_le_sum (f := fun d => wd K (b (k - 4 - d) - 1 / n) n) (fun _ _ => wd_nonneg _ _ _) (mem_range.2 (f5 n))).trans h2
        rw [bin_label (by omega) k3 k4]
        exact le_antisymm h3 (wd_nonneg _ _ _)
      · intro x _
        have hjx := hjx1 x
        have hjy := hjx2 x
        have h1 := r1 x (max (j x + 4) q) (by omega) (by omega) (F x) (f1 x)
        rw [z1 _ (by omega) (by omega)] at h1
        exact le_antisymm h1 (sum_nonneg fun _ _ => wd_nonneg _ _ _)
  · -- the places that wait
    have hq' : (0 : ℝ) < q' := by exact_mod_cast (by omega : 0 < q')
    have c0 : ∀ e, K < e + 20 → e + 4 < q' → 3 * (q' : ℝ) ^ 2 / 4096 ≤ cnt q' e := fun e he1 he2 => by
      rw [cnt, max_eq_right he2.le]
      have h1 : (L (q' + 1) : ℝ) ≤ L (e + 20) := by exact_mod_cast L_mono (by omega)
      have h2 := L_ge (q' + 1)
      have h3 := L_lt q'
      have h4 : (32768 : ℝ) ≤ q' := by exact_mod_cast (by omega : 32768 ≤ q')
      push_cast at h2
      nlinarith
    have c1 : ∀ e, K < e + 20 → e + 4 < q' → 0 < cnt q' e := fun e he1 he2 => lt_of_lt_of_le (by positivity) (c0 e he1 he2)
    have hx1 : ∀ e, ∑ x, ((m x : ℝ) - #(F x)) * (if e = j x then 1 else 0) ≤
        ∑ x, ω x * (((L (v x) - L q' : ℕ) : ℝ) * (if e = j x then 1 else 0)) + 50 := fun e => by
      have h1 := (abs_le.1 (f6 (Sum.inr e))).2
      have hV0 : ∀ x n, V x n (Sum.inr e) = 0 := fun x n => ite_eq_right (fun h => nomatch h)
      have hU0 : ∀ n d, U n d (Sum.inr e) = 0 := fun n d => ite_eq_right (fun h => nomatch h)
      have hVd1 : ∀ x, Vd x (Sum.inr e) = b q * (if e = j x then 1 else 0) := fun x => by
        simp only [Vd, Sum.inr.injEq]; split_ifs <;> ring
      simp only [hV0, hU0, hVd1, sum_const_zero, add_zero, zero_div, mul_zero] at h1
      have h2 : ∑ x, ((m x : ℝ) - #(F x)) * (b q * (if e = j x then 1 else 0)) = b q * ∑ x, ((m x : ℝ) - #(F x)) * (if e = j x then 1 else 0) := by
        rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
      have h3 : ∑ x, (m x : ℝ) / ((L (v x) - L (u x) : ℕ) : ℝ) * (((L (v x) - L q' : ℕ) : ℝ) * (b q * (if e = j x then 1 else 0))) =
          b q * ∑ x, ω x * (((L (v x) - L q' : ℕ) : ℝ) * (if e = j x then 1 else 0)) := by
        rw [mul_sum]; exact sum_congr rfl fun x _ => by simp only [ω]; ring
      rw [h2, h3, ← mul_sub, mul_comm 50 (b q)] at h1
      have := le_of_mul_le_mul_left h1 ht
      linarith
    have e1 : ∀ x, load q' K (H x) (m x - #(F x)) =
        ∑ e ∈ Ico (K - 19) (q' - 4), 1 / cnt q' e * (((m x : ℝ) - #(F x)) * (if e = j x then 1 else 0)) := fun x => by
      have hjy := hjx2 x
      have : ∀ e, 1 / cnt q' e * (((m x : ℝ) - #(F x)) * (if e = j x then 1 else 0)) =
          if e = j x then 1 / cnt q' e * ((m x : ℝ) - #(F x)) else 0 := fun e => by split_ifs <;> ring
      simp only [this, sum_ite_eq', mem_Ico]
      rw [load, Nat.cast_sub (f3 x)]
      by_cases hc : K < j x + 20
      · rw [ite_eq_left ⟨by simp only [j] at hjy ⊢; omega, hc⟩, ite_eq_left ⟨by omega, by omega⟩]
        ring
      · rw [ite_eq_right (fun h => hc h.2), ite_eq_right (by omega)]
    have e2 : ∑ e ∈ Ico (K - 19) (q' - 4), 1 / cnt q' e * ∑ x, ω x * (((L (v x) - L q' : ℕ) : ℝ) * (if e = j x then 1 else 0)) =
        ∑ x, load q K (H x) (m x) := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      have hjy := hjx2 x
      have : ∀ e, 1 / cnt q' e * (ω x * (((L (v x) - L q' : ℕ) : ℝ) * (if e = j x then 1 else 0))) =
          if e = j x then 1 / cnt q' e * (ω x * ((L (v x) - L q' : ℕ) : ℝ)) else 0 := fun e => by split_ifs <;> ring
      simp only [this, sum_ite_eq', mem_Ico]
      rw [hload]
      by_cases hc : K < j x + 20
      · rw [ite_eq_left (by omega), ite_eq_left (by simp only [u, v]; omega)]
        have h1 := c1 (j x) hc hjy
        have h2 : ((L (v x) - L q' : ℕ) : ℝ) = cnt q' (j x) := by
          rw [cnt_eq (by omega), max_eq_right hjy.le]
        rw [h2]; field_simp
      · rw [ite_eq_right (by omega), ite_eq_right (by simp only [u, v]; omega)]
    simp only [e1]
    rw [sum_comm]
    simp only [← mul_sum]
    have e3 : ∀ e ∈ Ico (K - 19) (q' - 4), 1 / cnt q' e * ∑ x, ((m x : ℝ) - #(F x)) * (if e = j x then 1 else 0) ≤
        1 / cnt q' e * ∑ x, ω x * (((L (v x) - L q' : ℕ) : ℝ) * (if e = j x then 1 else 0)) + 204800 / 3 / (q' : ℝ) ^ 2 := fun e he => by
      rw [mem_Ico] at he
      have h1 := c0 e (by omega) (by omega)
      have h2 := c1 e (by omega) (by omega)
      have h3 := mul_le_mul_of_nonneg_left (hx1 e) (show 0 ≤ 1 / cnt q' e by positivity)
      have h4 : 1 / cnt q' e * 50 ≤ 204800 / 3 / (q' : ℝ) ^ 2 := by
        rw [one_div_mul_eq_div, div_le_div_iff₀ h2 (by positivity)]
        linarith
      linarith
    refine (sum_le_sum e3).trans ?_
    rw [sum_add_distrib, e2, sum_const, nsmul_eq_mul, Nat.card_Ico]
    refine add_le_add le_rfl ?_
    by_cases hc : K < q' + 15
    · rw [ite_eq_left hc]
      have h1 : ((q' - 4 - (K - 19) : ℕ) : ℝ) ≤ 15 := by exact_mod_cast (by omega : q' - 4 - (K - 19) ≤ 15)
      calc _ ≤ 15 * (204800 / 3 / (q' : ℝ) ^ 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 1024000 / (q' : ℝ) ^ 2 := by ring
        _ ≤ _ := by gcongr; norm_num
    · rw [ite_eq_right hc, show q' - 4 - (K - 19) = 0 by omega]; simp

end MeirMoser
