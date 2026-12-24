import conjectures.union_closed_loglog.Interval
import conjectures.union_closed_loglog.Blocks

/-! The two bounds for the sizes `t i`: one for large ones, one for small ones. -/

namespace UCL
open Finset Real

variable {ι : Type} [DecidableEq ι] {A : Finset ι} {X : ι → ℕ → Bool} {n q : ℕ} {θ : ℝ} {S : Finset ℕ} {t : ℕ → ℝ}

omit [DecidableEq ι] in
lemma w_le_half (i : ℕ) (x : ι) : w A X i x ≤ 1 / 2 := by
  unfold w; split_ifs with h
  · exact h
  · norm_num

omit [DecidableEq ι] in
lemma w_nonneg' (i : ℕ) (x : ι) : 0 ≤ w A X i x := by
  unfold w u; split_ifs <;> positivity

omit [DecidableEq ι] in
lemma u_of_w {i : ℕ} {x : ι} {s : ℝ} (hs : 0 < s) (h : s ≤ w A X i x) : s ≤ u A X i x ∧ u A X i x ≤ 1 / 2 := by
  unfold w at h; split_ifs at h with h1
  · exact ⟨h, h1⟩
  · linarith

omit [DecidableEq ι] in
lemma cell_congr {i : ℕ} {x y : ι} (h : y ∈ cell A X i x) : cell A X i y = cell A X i x := by
  have h1 := (mem_filter.1 h).2
  ext v; simp only [cell, mem_filter]
  exact and_congr_right fun _ => ⟨fun h j hj => (h j hj).trans (h1 j hj), fun h j hj => (h j hj).trans (h1 j hj).symm⟩

omit [DecidableEq ι] in
lemma w_congr {i : ℕ} {x y : ι} (h : y ∈ cell A X i x) : w A X i y = w A X i x := by
  unfold w u; rw [cell_congr h]

omit [DecidableEq ι] in
/-- the entropy bound with every element a label of its own -/
theorem large_le (hA : A.Nonempty)
    (hM : ∀ (s : Fin (q + 1) → ℕ) (y : Fin (q + 1) → ι), (∀ j, s j < n) → (∀ j, y j ∈ A) →
      ¬ ∀ j k, (X (y j) (s k) = true ↔ j = k))
    (hS : ∀ i ∈ S, i < n) (ht : ∀ i ∈ S, 0 < t i) (ht2 : ∀ i ∈ S, t i ≤ 1 / 2)
    (htA : ∀ i ∈ S, θ * A.card ≤ (A.filter fun x => t i ≤ w A X i x).card) :
    θ * ∑ i ∈ S, t i * log (1 / t i) ≤ q * log (S.card + 1) := by
  have hA0 : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  set o : ℕ → ι → Bool := fun i x => if i ∈ S then X x i else true with ho
  have P : Proc A (hx X) o n := by
    refine ⟨?_, ?_, ?_⟩
    · intro v _ w _; rw [hx_eq]; intro j h; omega
    · intro i _ v _ w _ h; rw [hx_eq] at h ⊢; exact fun j hj => h j (by omega)
    · intro i _ v _ w _ h; rw [hx_eq] at h; simp only [ho]; rw [h i (by omega)]
  have h0 : (0 : ℝ) < (A.image (pat X S id)).card := by exact_mod_cast (hA.image _).card_pos
  have key := P.entropy_le hA (pat X S id) (by
    intro v _ w _ hvw i _
    simp only [ho]
    split_ifs with hi
    · have := Finset.ext_iff.1 hvw i
      simp only [mem_pat, id] at this
      refine Bool.eq_iff_iff.2 ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨j, _, h1, rfl⟩ := this.1 ⟨i, hi, h, rfl⟩; exact h1
      · obtain ⟨j, _, h1, rfl⟩ := this.2 ⟨i, hi, h, rfl⟩; exact h1
    · rfl) (fun _ => ((A.image (pat X S id)).card : ℝ)) (fun _ _ => h0) (by
    rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ h0.ne'])
  rw [sum_const, nsmul_eq_mul] at key
  have h1 : log ((A.image (pat X S id)).card : ℝ) ≤ q * log (S.card + 1) := by
    have := card_pat_le hM S hS (id : ℕ → ℕ)
    rw [image_id] at this
    calc _ ≤ log (((S.card : ℝ) + 1) ^ q) := log_le_log h0 (by exact_mod_cast this)
      _ = _ := by rw [log_pow]
  have h2 : A.card * (θ * ∑ i ∈ S, t i * log (1 / t i)) ≤
      ∑ i ∈ range n, ∑ x ∈ A, log ((cls A (hx X i) x).card / (ans A (hx X i) (o i) x).card) := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := S) (fun i hi => mem_range.2 (hS i hi)) ?_)
    · rw [mul_sum, mul_sum]
      refine sum_le_sum fun i hi => ?_
      have e : ∑ x ∈ A, log ((cls A (hx X i) x).card / (ans A (hx X i) (o i) x).card) =
          ∑ x ∈ A, binEntropy (u A X i x) := by
        have : ∀ x, ans A (hx X i) (o i) x = ans A (hx X i) (fun y => X y i) x := fun x => by
          ext v; simp only [ans, ho, mem_filter, ite_eq_left hi]
        simp only [this]
        rw [sum_log_eq]
        exact sum_congr rfl fun x hx => by rw [pr_eq_u Subset.rfl (fun _ _ => filter_subset _ _) hx]
      rw [e]
      have hti := ht i hi
      have h3 : ∀ x ∈ A.filter (fun x => t i ≤ w A X i x), t i * log (1 / t i) ≤ binEntropy (u A X i x) := by
        intro x hx
        obtain ⟨h4, h5⟩ := u_of_w hti (mem_filter.1 hx).2
        have h6 : binEntropy (t i) ≤ binEntropy (u A X i x) :=
          binEntropy_strictMonoOn.monotoneOn ⟨hti.le, by linarith⟩ ⟨by linarith, by linarith⟩ h4
        refine le_trans ?_ h6
        rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
        have h7 := negMulLog_nonneg (x := 1 - t i) (by linarith) (by linarith)
        have h8 : negMulLog (t i) = t i * log (1 / t i) := by unfold negMulLog; rw [one_div, log_inv]; ring
        linarith
      have h9 : 0 ≤ t i * log (1 / t i) :=
        mul_nonneg hti.le (log_nonneg (by rw [le_div_iff₀ hti]; linarith [ht2 i hi]))
      calc _ = (θ * A.card) * (t i * log (1 / t i)) := by ring
        _ ≤ ((A.filter fun x => t i ≤ w A X i x).card : ℝ) * (t i * log (1 / t i)) :=
            mul_le_mul_of_nonneg_right (htA i hi) h9
        _ = ∑ x ∈ A.filter (fun x => t i ≤ w A X i x), t i * log (1 / t i) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ A.filter (fun x => t i ≤ w A X i x), binEntropy (u A X i x) := sum_le_sum h3
        _ ≤ _ := by
            refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => ?_
            refine binEntropy_nonneg (by unfold u; positivity) ?_
            unfold u
            exact div_le_one_of_le₀ (by exact_mod_cast card_le_card (filter_subset _ _)) (Nat.cast_nonneg _)
    · intro i _ _
      refine sum_nonneg fun x hx' => log_nonneg ?_
      rw [le_div_iff₀ (ans_pos hx'), one_mul]
      exact_mod_cast card_le_card fun v hv => by
        simp only [ans, cls, mem_filter] at hv ⊢; exact ⟨hv.1, hv.2.1⟩
  have h3 := h2.trans (key.trans (mul_le_mul_of_nonneg_left h1 hA0.le))
  exact le_of_mul_le_mul_left h3 hA0

omit [DecidableEq ι] in
lemma hits_le {A B : Finset ι} {i : ℕ} (hBA : B ⊆ A)
    (hB : ∀ x ∈ B, cell A X i x ⊆ B) {s : ℝ} (hs : ∀ x ∈ B, u A X i x ≤ s) :
    ((B.filter fun x => X x i = true).card : ℝ) ≤ s * B.card := by
  rw [← sum_pr B (hx X i) (fun y => X y i), mul_comm, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun x h => by rw [pr_eq_u hBA hB h]; exact hs x h

/-- cutting into intervals of weight at most `l` -/
lemma exists_cut (S : Finset ℕ) (t : ℕ → ℝ) (ht : ∀ i ∈ S, 0 ≤ t i) {l : ℝ} (hl : 0 < l)
    (htl : ∀ i ∈ S, t i ≤ l / 2) :
    ∃ g : ℕ → ℕ, Monotone g ∧ (∀ i ∈ S, g i < ⌊(∑ i ∈ S, t i) / (l / 2)⌋₊ + 1) ∧
      ∀ k, ∑ i ∈ S.filter (fun i => g i = k), t i ≤ l := by
  have hl2 : 0 < l / 2 := by linarith
  set s : ℕ → ℝ := fun i => ∑ j ∈ S.filter (fun j => j < i), t j with hs
  have hs0 : ∀ i, 0 ≤ s i := fun i => sum_nonneg fun j hj => ht j (mem_filter.1 hj).1
  have hsm : Monotone s := fun i j hij => by
    refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k hk _ => ht k (mem_filter.1 hk).1
    obtain ⟨h1, h2⟩ := mem_filter.1 hk
    exact mem_filter.2 ⟨h1, by omega⟩
  refine ⟨fun i => ⌊s i / (l / 2)⌋₊, fun i j hij => ?_, fun i _ => ?_, fun k => ?_⟩
  · exact Nat.floor_le_floor (div_le_div_of_nonneg_right (hsm hij) hl2.le)
  · refine Nat.lt_succ_of_le (Nat.floor_le_floor (div_le_div_of_nonneg_right ?_ hl2.le))
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j hj _ => ht j hj
  · set I := S.filter fun i => ⌊s i / (l / 2)⌋₊ = k with hI
    rcases I.eq_empty_or_nonempty with h | h
    · rw [h, sum_empty]; exact hl.le
    have ha := I.min'_mem h
    have hc := I.max'_mem h
    set a := I.min' h with had
    set c := I.max' h with hcd
    obtain ⟨ha1, ha2⟩ := mem_filter.1 ha
    obtain ⟨hc1, hc2⟩ := mem_filter.1 hc
    have h1 : (k : ℝ) * (l / 2) ≤ s a := by
      rw [← le_div_iff₀ hl2, ← ha2]; exact Nat.floor_le (div_nonneg (hs0 a) hl2.le)
    have h2 : s c < (k + 1) * (l / 2) := by
      rw [← div_lt_iff₀ hl2, ← hc2]; exact Nat.lt_floor_add_one _
    have h3 : s a + ∑ i ∈ I.erase c, t i ≤ s c := by
      rw [hs]
      dsimp only
      rw [← sum_union]
      · refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j hj _ => ht j (mem_filter.1 hj).1
        rcases mem_union.1 hj with hj | hj
        · obtain ⟨h4, h5⟩ := mem_filter.1 hj
          exact mem_filter.2 ⟨h4, lt_of_lt_of_le h5 (I.min'_le_max' h)⟩
        · obtain ⟨h4, h5⟩ := mem_erase.1 hj
          exact mem_filter.2 ⟨(mem_filter.1 h5).1, lt_of_le_of_ne (I.le_max' j h5) h4⟩
      · rw [disjoint_left]
        intro j hj hj2
        have h4 := I.min'_le j (mem_erase.1 hj2).2
        have h5 := (mem_filter.1 hj).2
        omega
    have h4 : t c + ∑ i ∈ I.erase c, t i = ∑ i ∈ I, t i := add_sum_erase I t hc
    have h5 := htl c hc1
    linarith

/-- the entropy bound with good blocks -/
theorem small_le (hq : 1 ≤ q) (hA : A.Nonempty)
    (hM : ∀ (s : Fin (q + 1) → ℕ) (y : Fin (q + 1) → ι), (∀ j, s j < n) → (∀ j, y j ∈ A) →
      ¬ ∀ j k, (X (y j) (s k) = true ↔ j = k))
    (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hS : ∀ i ∈ S, i < n) (ht : ∀ i ∈ S, 0 < t i)
    (htA : ∀ i ∈ S, θ * A.card ≤ (A.filter fun x => t i ≤ w A X i x).card)
    {l : ℝ} (hl : 0 < l) (hl2 : l ≤ 1 / 2) (htl : ∀ i ∈ S, t i ≤ l / 2) :
    log (1 / l) * (θ / 32 * ∑ i ∈ S, t i) ≤
      q * log (2 * (2 * (∑ i ∈ S, t i) + 1) * (2 / θ) ^ (2 * q) / l) := by
  have hA0 : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have ht0 : ∀ i ∈ S, 0 ≤ t i := fun i hi => (ht i hi).le
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ∑ i ∈ S, t i := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by rw [hm]; exact sum_nonneg ht0
  obtain ⟨g, hg, hgR, hgs⟩ := exists_cut S t ht0 hl htl
  set G : ℕ → Finset ι := fun i => A.filter fun x => t i ≤ w A X i x ∧ X x i = false with hG
  have hGc : ∀ i ∈ S, θ / 2 * A.card ≤ (G i).card := by
    intro i hi
    have h1 := hits_le (A := A) (B := A.filter fun x => t i ≤ w A X i x) (X := X) (i := i) (filter_subset _ _)
      (fun x hx y hy => by
        obtain ⟨_, h2⟩ := mem_filter.1 hx
        exact mem_filter.2 ⟨(mem_filter.1 hy).1, by rw [w_congr hy]; exact h2⟩)
      (fun x hx => (u_of_w (ht i hi) (mem_filter.1 hx).2).2)
    have h2 := card_filter_add_card_filter_not (s := A.filter fun x => t i ≤ w A X i x) (fun x => X x i = true)
    have h3 : (A.filter fun x => t i ≤ w A X i x).filter (fun x => ¬ X x i = true) = G i := by
      rw [filter_filter]; simp only [hG, Bool.not_eq_true]
    rw [h3] at h2
    have h4 : (((A.filter fun x => t i ≤ w A X i x).filter (fun x => X x i = true)).card : ℝ) + (G i).card =
        (A.filter fun x => t i ≤ w A X i x).card := by exact_mod_cast h2
    have := htA i hi
    linarith
  obtain ⟨b, hb, hb1⟩ := good_blocks A X n q θ S t G hA hM hθ hθ1 hS ht0 (fun i _ => filter_subset _ _)
    (fun i _ x hx => (mem_filter.1 hx).2.2) hGc
  have h1 := intervals (X := X) hA S hS g hg hgR b t ht0 hl hl2 (fun k _ => hgs k)
  have hlog : 0 ≤ log (1 / l) := log_nonneg (by rw [le_div_iff₀ hl]; linarith)
  have h2 : θ / 16 * A.card * m ≤ ∑ i ∈ S, t i *
        (A.filter fun x => t i ≤ u A X i x ∧ ∀ k ∈ S, g k = g i → b k = b i → X x k = false).card := by
    rw [hm]
    refine hb1.trans (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (ht0 i hi))
    exact_mod_cast card_le_card fun x hx => by
      obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
      obtain ⟨hx3, hx4, _⟩ := mem_filter.1 hx1
      exact mem_filter.2 ⟨hx3, (u_of_w (ht i hi) hx4).1, fun k hk _ hk2 => hx2 k hk hk2⟩
  -- the number of patterns
  set R := ⌊(∑ i ∈ S, t i) / (l / 2)⌋₊ + 1 with hR
  set J := ⌈(2 / θ) ^ (2 * q)⌉₊ with hJ
  have h3 : (S.image fun i => (g i, b i)).card ≤ R * (J + 1) := by
    have : (S.image fun i => (g i, b i)) ⊆ range R ×ˢ range (J + 1) := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hp
      exact mem_product.2 ⟨mem_range.2 (hgR i hi), mem_range.2 (Nat.lt_succ_of_le (hb i hi))⟩
    simpa using card_le_card this
  have h4 := card_pat_le hM S hS (fun i => (g i, b i))
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (2 / θ) ^ (2 * q) := ⟨_, rfl⟩
  have hP4 : 4 ≤ P := by
    have h5 : (2 : ℝ) ≤ 2 / θ := by rw [le_div_iff₀ hθ]; linarith
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ (2 / θ) ^ 2 := pow_le_pow_left₀ (by norm_num) h5 2
      _ ≤ _ := by rw [hP]; exact pow_le_pow_right₀ (by linarith) (by omega)
  have hRr : (R : ℝ) ≤ (2 * m + 1) / l := by
    have h5 : (⌊(∑ i ∈ S, t i) / (l / 2)⌋₊ : ℝ) ≤ m / (l / 2) := by
      rw [hm]; exact Nat.floor_le (div_nonneg (by rw [← hm]; exact hm0) (by linarith))
    have h6 : (1 : ℝ) ≤ 1 / l := by rw [le_div_iff₀ hl]; linarith
    have h7 : m / (l / 2) = 2 * m / l := by field_simp
    rw [hR]; push_cast; rw [add_div]; linarith
  have hJr : (J : ℝ) + 1 ≤ 3 / 2 * P := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ (2 / θ) ^ (2 * q) by positivity)).le
    rw [← hJ, ← hP] at this; linarith
  have h5 : ((A.image (pat X S fun i => (g i, b i))).card : ℝ) ≤ (2 * (2 * m + 1) * P / l) ^ q := by
    refine le_trans (by exact_mod_cast h4) (show (((S.image fun i => (g i, b i)).card : ℝ) + 1) ^ q ≤ _ from ?_)
    refine pow_le_pow_left₀ (by positivity) ?_ q
    have h6 : ((S.image fun i => (g i, b i)).card : ℝ) ≤ R * (J + 1) := by exact_mod_cast h3
    have h7 : (R : ℝ) * (J + 1) ≤ (2 * m + 1) / l * (3 / 2 * P) := by gcongr
    have h8 : (1 : ℝ) ≤ (2 * m + 1) / l := by rw [le_div_iff₀ hl]; linarith
    have h9 : 2 * (2 * m + 1) * P / l = (2 * m + 1) / l * (2 * P) := by ring
    rw [h9]; nlinarith
  have h0 : (0 : ℝ) < (A.image (pat X S fun i => (g i, b i))).card := by
    exact_mod_cast (hA.image _).card_pos
  have h6 := log_le_log h0 h5
  rw [log_pow] at h6
  rw [← hm, ← hP]
  refine le_of_mul_le_mul_left ?_ hA0
  calc A.card * (log (1 / l) * (θ / 32 * m)) = 1 / 2 * log (1 / l) * (θ / 16 * A.card * m) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ _ := h1
    _ ≤ _ := mul_le_mul_of_nonneg_left h6 hA0.le

end UCL
