import conjectures.normality_measure_minimum.Digits

/-! Each word of length `k` starts exactly once at a fixed offset in `2 ^ k` consecutive words of the block. -/

namespace NormalityMeasure

open Finset

lemma testBit_eq_of_div {k n n' j : ℕ} (h : n / 2 ^ k = n' / 2 ^ k) (hj : k ≤ j) :
    n.testBit j = n'.testBit j := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
  have := congrArg (fun x => Nat.testBit x t) h
  simpa [Nat.testBit_div_two_pow, Nat.add_comm] using this

lemma testBit_eq_of_mod {k n n' j : ℕ} (h : n % 2 ^ k = n' % 2 ^ k) (hj : j < k) :
    n.testBit j = n'.testBit j := by
  have := congrArg (fun x => Nat.testBit x j) h
  simpa [Nat.testBit_mod_two_pow, hj] using this

lemma mod_eq_of_testBit {k n n' : ℕ} (h : ∀ j < k, n.testBit j = n'.testBit j) :
    n % 2 ^ k = n' % 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < k
  · simp [Nat.testBit_mod_two_pow, hj, h j hj]
  · simp [Nat.testBit_mod_two_pow, hj]

lemma bit_eq {n n' j : ℕ} (h : n.testBit j = n'.testBit j) : bit n j - bit n' j = 0 := by
  unfold bit; rw [h, sub_self]

lemma dig_sub (m n n' i : ℕ) :
    dig m n i - dig m n' i = ∑ j ∈ range m, (bit n j - bit n' j) * ((Nat.choose (i + j) j : ℕ) : ZMod 2) := by
  unfold dig; rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring

/-- `dig` only sees the first `m` binary digits. -/
lemma dig_congr {m n n' i : ℕ} (h : n % 2 ^ m = n' % 2 ^ m) : dig m n i = dig m n' i := by
  rw [← sub_eq_zero, dig_sub]
  refine sum_eq_zero fun j hj => ?_
  rw [bit_eq (testBit_eq_of_mod h (mem_range.1 hj)), zero_mul]

/-- Rows `i, …, i + k - 1` recover the first `k` binary digits, if nothing else differs. -/
lemma rows_inj {m k i n n' : ℕ} (hk : k ≤ m)
    (h0 : ∀ s < k, ∀ j, k ≤ j → j < m →
      (bit n j - bit n' j) * ((Nat.choose (i + s + j) j : ℕ) : ZMod 2) = 0)
    (h : ∀ s < k, dig m n (i + s) = dig m n' (i + s)) : ∀ j < k, n.testBit j = n'.testBit j := by
  intro j hj
  refine bit_inj (pascal_inj k i (fun j => bit n j - bit n' j) (fun s hs => ?_) j hj)
  have a := sub_eq_zero.2 (h s hs)
  rw [dig_sub, ← sum_subset (range_mono hk)] at a
  · rw [← a]
    refine sum_congr rfl fun j _ => ?_
    have : ((i : ℤ) + s + j) = ((i + s + j : ℕ) : ℤ) := by push_cast; ring
    rw [this, Ring.choose_natCast]; push_cast; ring
  · intro j hj hj'
    exact h0 s hs j (by simpa using hj') (mem_range.1 hj)

lemma eq_of_div_testBit {k n n' : ℕ} (h : n / 2 ^ k = n' / 2 ^ k)
    (h' : ∀ j < k, n.testBit j = n'.testBit j) : n = n' := by
  apply Nat.eq_of_testBit_eq
  intro j
  rcases lt_or_ge j k with hj | hj
  · exact h' j hj
  · exact testBit_eq_of_div h hj

/-- A window inside a word. -/
lemma inside_inj {m k i n n' : ℕ} (hk : k ≤ m) (hn : n / 2 ^ k = n' / 2 ^ k)
    (h : ∀ s < k, dig m n (i + s) = dig m n' (i + s)) : n = n' :=
  eq_of_div_testBit hn (rows_inj hk
    (fun s _ j hj _ => by rw [bit_eq (testBit_eq_of_div hn hj), zero_mul]) h)

/-- A window across the end of a word: `r` digits of word `n - 1`, then `k - r` digits of word `n`. -/
lemma across_inj {a m k r n n' : ℕ} (hm : m = 2 ^ a) (hk : k ≤ m) (hr : r ≤ k)
    (hn : n / 2 ^ k = n' / 2 ^ k)
    (h1 : ∀ s < r, dig m (n + 2 ^ m - 1) (m - r + s) = dig m (n' + 2 ^ m - 1) (m - r + s))
    (h2 : ∀ s < k - r, dig m n s = dig m n' s) : n = n' := by
  have t : ∀ j < r, (n + 2 ^ m - 1).testBit j = (n' + 2 ^ m - 1).testBit j := by
    refine rows_inj (i := m - r) (m := m) (by omega) (fun s hs j hj hjm => ?_) h1
    rw [choose_even (a := a) (by omega) (by omega) (by omega), mul_zero]
  have t' : ∀ j < r, n.testBit j = n'.testBit j := by
    have e := mod_eq_of_testBit t
    have p := Nat.one_le_two_pow (n := m)
    have e1 : (n + 2 ^ m) ≡ (n' + 2 ^ m) [MOD 2 ^ r] := by
      have := Nat.ModEq.add_right 1 (show (n + 2 ^ m - 1) ≡ (n' + 2 ^ m - 1) [MOD 2 ^ r] from e)
      rwa [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at this
    exact fun j hj => testBit_eq_of_mod (Nat.ModEq.add_right_cancel' _ e1) hj
  refine eq_of_div_testBit hn fun j hj => ?_
  refine bit_inj (pascal_inj k (-(r : ℤ)) (fun j => bit n j - bit n' j) (fun s hs => ?_) j hj)
  rcases lt_or_ge s r with hsr | hsr
  · refine sum_eq_zero fun j _ => ?_
    rcases lt_or_ge j r with hjr | hjr
    · simp only [bit_eq (t' j hjr), zero_mul]
    · have : (-(r : ℤ) + s + j) = ((s + j - r : ℕ) : ℤ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [this, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega)]; simp
  · have b := sub_eq_zero.2 (h2 (s - r) (by omega))
    rw [dig_sub, ← sum_subset (range_mono hk)] at b
    · rw [← b]
      refine sum_congr rfl fun j _ => ?_
      have : (-(r : ℤ) + s + j) = ((s - r + j : ℕ) : ℤ) := by
        rw [Nat.cast_add, Nat.cast_sub hsr]; ring
      rw [this, Ring.choose_natCast]; push_cast; ring
    · intro j _ hj'
      rw [bit_eq (testBit_eq_of_div hn (by simpa using hj')), zero_mul]

/-- A map on `ℕ` to words of length `k`, injective on every aligned group of `2 ^ k` numbers, takes the
value `X` in the first `q` places `q / 2 ^ k` times, up to one. -/
lemma count_err {k : ℕ} (w : ℕ → Fin k → ZMod 2) (X : Fin k → ZMod 2)
    (hw : ∀ n n', n / 2 ^ k = n' / 2 ^ k → w n = w n' → n = n') (q : ℕ) :
    |(((range q).filter fun n => w n = X).card : ℝ) - q / 2 ^ k| ≤ 1 := by
  have pos : 0 < 2 ^ k := by positivity
  have one : ∀ g, ((Ico (g * 2 ^ k) ((g + 1) * 2 ^ k)).filter fun n => w n = X).card = 1 := by
    intro g
    have inj : Set.InjOn w (Ico (g * 2 ^ k) ((g + 1) * 2 ^ k) : Finset ℕ) := by
      intro n hn n' hn' h
      simp only [coe_Ico, Set.mem_Ico] at hn hn'
      refine hw n n' ?_ h
      rw [Nat.div_eq_of_lt_le hn.1 hn.2, Nat.div_eq_of_lt_le hn'.1 hn'.2]
    have im : (Ico (g * 2 ^ k) ((g + 1) * 2 ^ k)).image w = univ := by
      apply eq_univ_of_card
      rw [card_image_of_injOn inj, Nat.card_Ico, Fintype.card_fun, ZMod.card, Fintype.card_fin,
        add_mul, one_mul, Nat.add_sub_cancel_left]
    obtain ⟨n, hn, hX⟩ := mem_image.1 (im ▸ mem_univ X)
    rw [card_eq_one]
    refine ⟨n, eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨hn, hX⟩, fun n' hn' => ?_⟩⟩
    have := mem_filter.1 hn'
    exact inj (mem_coe.2 this.1) (mem_coe.2 hn) (this.2.trans hX.symm)
  have full : ∀ g, ((range (g * 2 ^ k)).filter fun n => w n = X).card = g := by
    intro g
    induction g with
    | zero => simp
    | succ g ih =>
      rw [range_eq_Ico, ← Ico_union_Ico_eq_Ico (Nat.zero_le (g * 2 ^ k))
        (Nat.mul_le_mul_right _ (Nat.le_succ g)), filter_union, card_union_of_disjoint
        (disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)), one g, ← range_eq_Ico, ih]
  have lo : q / 2 ^ k ≤ ((range q).filter fun n => w n = X).card := by
    conv_lhs => rw [← full (q / 2 ^ k)]
    exact card_le_card (filter_subset_filter _ (range_mono (Nat.div_mul_le_self _ _)))
  have up : ((range q).filter fun n => w n = X).card ≤ q / 2 ^ k + 1 := by
    rw [← full (q / 2 ^ k + 1)]
    exact card_le_card (filter_subset_filter _ (range_mono (Nat.lt_div_mul_add pos |>.le.trans
      (by rw [add_mul, one_mul]))))
  have d1 : ((q / 2 ^ k : ℕ) : ℝ) ≤ q / 2 ^ k := by
    have := @Nat.cast_div_le ℝ _ _ _ q (2 ^ k); simpa using this
  have d2 : (q : ℝ) / 2 ^ k ≤ (q / 2 ^ k : ℕ) + 1 := by
    rw [div_le_iff₀ (by positivity)]
    have := (Nat.lt_div_mul_add (a := q) pos).le
    have : q ≤ (q / 2 ^ k + 1) * 2 ^ k := by rw [add_mul, one_mul]; exact this
    exact_mod_cast this
  have lo' : ((q / 2 ^ k : ℕ) : ℝ) ≤ (((range q).filter fun n => w n = X).card : ℝ) := by exact_mod_cast lo
  have up' : (((range q).filter fun n => w n = X).card : ℝ) ≤ (q / 2 ^ k : ℕ) + 1 := by exact_mod_cast up
  rw [abs_le]; constructor <;> linarith

end NormalityMeasure
