import conjectures.hibbard_deletion.Cells

/-! Walkers that start at different times, and the sums that count the cells. -/

namespace HD

open Finset Function

variable {n M q L : ℕ}

/-- The end of the walker that starts at the smallest key after `v` updates. -/
def late (M : ℕ) (v : ℕ) (c : Fin n → ℕ) (l : List (Fin n × ℕ)) : ℕ :=
  go (hop1 M) (run c (l.take v)) (nxt M (run c (l.take v)) 0) (l.drop v)

lemma Fits.take {l : List (Fin n × ℕ)} (h : Fits M l) (v : ℕ) : Fits M (l.take v) :=
  fun p hp => h p (List.mem_of_mem_take hp)

lemma Fits.drop {l : List (Fin n × ℕ)} (h : Fits M l) (v : ℕ) : Fits M (l.drop v) :=
  fun p hp => h p (List.mem_of_mem_drop hp)

lemma late_mem {join : BinaryTree ℕ → BinaryTree ℕ → BinaryTree ℕ} (hj : BinaryTree.Keeps join)
    (hw : Walks join) {t : BinaryTree ℕ} {c : Fin n → ℕ} (h : Inv t c)
    (hc : ∀ k, c k ∈ Icc 1 M) {l : List (Fin n × ℕ)} (hl : Fits M l) (hg : Good c l) (v : ℕ) :
    late M v c l ∈ (trun join t c l).spine ∨ M < late M v c l := by
  have hg' : Good c (l.take v ++ l.drop v) := by rwa [List.take_append_drop]
  obtain ⟨h1, h2⟩ := good_append.1 hg'
  have h3 := inv_run hj h h1
  have h4 := run_mem hc (hl.take v)
  have h5 := go_mem_spine hj hw h3 h4 (hl.drop v) h2 (nxt_mem_spine h3 h4)
  rwa [← trun_append, List.take_append_drop] at h5

lemma EE_late (hn : 0 < n) (hM : 0 < M) {T w : ℕ} (hw : w ≤ T) {ψ : ℕ → ℝ} (hψ : ∀ y, 0 ≤ ψ y) :
    EE n M T (fun c l => ψ (late M (T - w) c l)) ≤
      EE n M w (fun c l => ψ (go (hop1 M) c (nxt M c 0) l)) := by
  have h := EE_window (n := n) (M := M) hn hM (T - w) w
    (F := fun c l => ψ (go (hop1 M) c (nxt M c 0) l)) (fun _ _ => hψ _)
  rwa [Nat.sub_add_cancel hw] at h

/-- Only the first `v` updates matter for what is seen there. -/
lemma EE_prefix (hn : 0 < n) (hM : 0 < M) (v w : ℕ) {F : (Fin n → ℕ) → List (Fin n × ℕ) → ℝ}
    (hF : ∀ c l, 0 ≤ F c l) :
    EE n M (v + w) (fun c l => F c (l.take v)) ≤ EE n M v F := by
  classical
  unfold EE
  refine cav_mono fun c _ => ?_
  rw [lav_append]
  refine lav_mono fun l hl _ => ?_
  refine le_trans (lav_mono (H := fun _ => if Good c l then F c l else 0) fun l' _ _ => ?_)
    (lav_const hn hM w _).le
  have e1 : (l ++ l').take v = l := by rw [← hl]; exact List.take_left
  beta_reduce
  rw [e1]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (good_append.1 h1).1 h2
  · exact hF _ _
  · exact le_rfl

/-! ### Sums -/

/-- The bound for two cells at distance `d`. -/
noncomputable def dec (d : ℕ) : ℝ := if d < 2 then 1 else 10000 / ((d : ℝ) - 1) ^ 2

lemma dec_nonneg (d : ℕ) : 0 ≤ dec d := by unfold dec; split_ifs <;> positivity

lemma sum_inv_sq (m : ℕ) : ∑ j ∈ range m, 1 / ((j : ℝ) + 1) ^ 2 ≤ 2 - 2 / ((m : ℝ) + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_range_succ]
    have h1 : 1 / ((m : ℝ) + 1) ^ 2 ≤ 2 / ((m : ℝ) + 1) - 2 / ((m : ℝ) + 1 + 1) := by
      have h0 : (0 : ℝ) ≤ m := by positivity
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) h0]
    push_cast
    linarith

lemma sum_dec (m : ℕ) : ∑ d ∈ range m, dec d ≤ 20002 := by
  have h1 : ∑ d ∈ range m, dec d ≤ ∑ d ∈ range (m + 2), dec d :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun d _ _ => dec_nonneg d
  refine h1.trans ?_
  rw [sum_range_succ', sum_range_succ']
  have h2 : ∀ d ∈ range m, dec (d + 1 + 1) = 10000 * (1 / ((d : ℝ) + 1) ^ 2) := by
    intro d _
    unfold dec
    rw [ite_eq_right (by omega)]
    push_cast
    ring_nf
  rw [sum_congr rfl h2, ← mul_sum]
  have h3 := sum_inv_sq m
  have h4 : 0 ≤ 2 / ((m : ℝ) + 1) := by positivity
  have h5 : dec (0 + 1) = 1 := by simp [dec]
  have h6 : dec 0 = 1 := by simp [dec]
  rw [h5, h6]
  linarith

lemma sum_dec_down (q s : ℕ) : ∑ i ∈ range q, (if i ≤ s then dec (s - i) else 0) ≤ 20002 := by
  rw [← sum_filter]
  have h1 : ∑ i ∈ (range q).filter (fun i => i ≤ s), dec (s - i) =
      ∑ d ∈ ((range q).filter (fun i => i ≤ s)).image (fun i => s - i), dec d := by
    rw [sum_image]
    intro a ha b hb hab
    simp only [coe_filter, Set.mem_setOf_eq] at ha hb hab
    omega
  rw [h1]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (t := range (s + 1)) ?_ fun d _ _ => dec_nonneg d)
    (sum_dec _)
  intro d hd
  simp only [mem_image, mem_filter, mem_range] at hd ⊢
  omega

lemma sum_dec_up (q s : ℕ) : ∑ i ∈ range q, (if s ≤ i then dec (i - s) else 0) ≤ 20002 := by
  rw [← sum_filter]
  have h1 : ∑ i ∈ (range q).filter (fun i => s ≤ i), dec (i - s) =
      ∑ d ∈ ((range q).filter (fun i => s ≤ i)).image (fun i => i - s), dec d := by
    rw [sum_image]
    intro a ha b hb hab
    simp only [coe_filter, Set.mem_setOf_eq] at ha hb hab
    omega
  rw [h1]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (t := range q) ?_ fun d _ _ => dec_nonneg d)
    (sum_dec _)
  intro d hd
  simp only [mem_image, mem_filter, mem_range] at hd ⊢
  omega

lemma sum_dec_dist (q s : ℕ) : ∑ i ∈ range q, dec (max s i - min s i) ≤ 40004 := by
  have h1 : ∀ i ∈ range q, dec (max s i - min s i) ≤
      (if i ≤ s then dec (s - i) else 0) + (if s ≤ i then dec (i - s) else 0) := by
    intro i _
    rcases le_total i s with h | h
    · rw [ite_eq_left h, max_eq_left h, min_eq_right h]
      have : 0 ≤ (if s ≤ i then dec (i - s) else 0) := by
        split_ifs; exacts [dec_nonneg _, le_rfl]
      linarith
    · rw [ite_eq_left h, max_eq_right h, min_eq_left h]
      have : 0 ≤ (if i ≤ s then dec (s - i) else 0) := by
        split_ifs; exacts [dec_nonneg _, le_rfl]
      linarith
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib]
  have := sum_dec_down q s
  have := sum_dec_up q s
  linarith

end HD
