import conjectures.posa_square_cycle.Levels

/-!
The interval lemma, as a statement about four rows of zeros and ones.

`Iv` : the intervals of an edge `e = xy`: from a place `a k` seen by both ends, over places seen by
exactly one end, to the next place `b k` seen by both.
-/

namespace Posa

open Finset

/-- intervals of the sum of two rows, `r` of them in every period -/
structure Iv (X Y : ℕ → ℕ) (c r : ℕ) (a b : ℕ → ℕ) : Prop where
  lt : ∀ k, a k < b k
  le : ∀ k, b k ≤ a (k + 1)
  pa : ∀ k, a (k + r) = a k + c
  pb : ∀ k, b (k + r) = b k + c
  va : ∀ k, X (a k) = 1 ∧ Y (a k) = 1
  vb : ∀ k, X (b k) = 1 ∧ Y (b k) = 1
  mid : ∀ k t, a k < t → t < b k → X t + Y t = 1
  span : ∀ k s, a k + 2 * s ≤ b (k + s)
  wa : ∀ k, (∑ i ∈ range (a k), (X i + Y i) : ℕ) = a k + k
  wb : ∀ k, (∑ i ∈ range (b k), (X i + Y i) : ℕ) = b k + k + 1

theorem four_sum {X : ℕ → ℕ} (h1 : ∀ t, X t ≤ 1)
    (h4 : ∀ t, X t + X (t + 1) + X (t + 2) + X (t + 3) ≤ 3) (N : ℕ) :
    ∀ s, ∑ i ∈ range (s + N), X i + N / 4 ≤ ∑ i ∈ range s, X i + N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro s
    by_cases hN : N < 4
    · have : N = 0 ∨ N = 1 ∨ N = 2 ∨ N = 3 := by omega
      have e0 := h1 s
      have e1 := h1 (s + 1)
      have e2 := h1 (s + 2)
      rcases this with rfl | rfl | rfl | rfl
      · simp
      · simp only [sum_range_succ]; omega
      · rw [show s + 2 = s + 1 + 1 by ring]; simp only [sum_range_succ]; omega
      · rw [show s + 3 = s + 1 + 1 + 1 by ring]; simp only [sum_range_succ]
        rw [show s + 1 + 1 = s + 2 by ring]; omega
    · obtain ⟨M, rfl⟩ : ∃ M, N = M + 4 := ⟨N - 4, by omega⟩
      have h := ih M (by omega) s
      have h' := h4 (s + M)
      rw [show s + (M + 4) = s + M + 1 + 1 + 1 + 1 by ring]
      simp only [sum_range_succ]
      rw [show s + M + 1 + 1 = s + M + 2 by ring, show s + M + 2 + 1 = s + M + 3 by ring]
      omega

theorem exists_iv {X Y : ℕ → ℕ} {c r : ℕ} (hc : 0 < c) (hr : 1 ≤ r)
    (hX : ∀ t, X t ≤ 1) (hY : ∀ t, Y t ≤ 1) (pX : ∀ t, X (t + c) = X t) (pY : ∀ t, Y (t + c) = Y t)
    (hX4 : ∀ t, X t + X (t + 1) + X (t + 2) + X (t + 3) ≤ 3)
    (hY4 : ∀ t, Y t + Y (t + 1) + Y (t + 2) + Y (t + 3) ≤ 3)
    (hsum : ∑ i ∈ range c, (X i + Y i) = c + r) : ∃ a b, Iv X Y c r a b := by
  classical
  set v : ℕ → ℤ := fun t => (X t + Y t : ℕ) - 1 with hv
  have hwalk : ∀ t, walk v t = (∑ i ∈ range t, (X i + Y i) : ℕ) - t := by
    intro t; simp only [walk, hv, sum_sub_distrib]; push_cast; simp
  have hper : ∀ t, v (t + c) = v t := fun t => by simp only [hv, pX, pY]
  have hr' : walk v c = r := by rw [hwalk, hsum]; push_cast; ring
  have hle : ∀ t, v t ≤ 1 := fun t => by have := hX t; have := hY t; simp only [hv]; omega
  have hone : ∀ t, v t = 1 → X t = 1 ∧ Y t = 1 := fun t h => by
    have := hX t; have := hY t; simp only [hv] at h; omega
  have ha : ∀ k : ℕ, ∃ a, walk v a = k ∧ v a = 1 ∧ ∀ t, a < t → (k : ℤ) + 1 ≤ walk v t := by
    intro k
    obtain ⟨a, _, h⟩ := last_up (t₀ := 0) (m := k) hc hper (by omega) hle (by simp [walk])
    exact ⟨a, h⟩
  choose a a1 a2 a3 using ha
  have hb : ∀ k : ℕ, ∃ b, a k < b ∧ walk v b = k + 1 ∧ v b = 1 ∧ ∀ t, a k < t → t < b → v t = 0 :=
    fun k => next_up hper (by omega) hle (by rw [walk_succ, a1, a2]) (a3 k)
  choose b b1 b2 b3 b4 using hb
  have huniq : ∀ (k : ℕ) t, walk v t = k → (∀ s, t < s → (k : ℤ) + 1 ≤ walk v s) → t = a k := by
    intro k t h1 h2
    rcases lt_trichotomy t (a k) with h | h | h
    · have := h2 _ h; rw [a1] at this; omega
    · exact h
    · have := a3 k _ h; omega
  have hpa : ∀ k, a (k + r) = a k + c := by
    intro k
    refine (huniq (k + r) (a k + c) (by rw [walk_per hper, a1, hr']; push_cast; ring) ?_).symm
    intro s hs
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + c := ⟨s - c, by omega⟩
    have := a3 k s' (by omega)
    rw [walk_per hper, hr']; push_cast; omega
  have hpb : ∀ k, b (k + r) = b k + c := by
    intro k
    have h1 := b1 k
    have h2 := b1 (k + r)
    rw [hpa] at h2
    rcases lt_trichotomy (b (k + r)) (b k + c) with h | h | h
    · have := b4 k (b (k + r) - c) (by omega) (by omega)
      rw [← hper, Nat.sub_add_cancel (by omega), b3] at this; omega
    · exact h
    · have := b4 (k + r) (b k + c) (by rw [hpa]; omega) h
      rw [hper, b3] at this; omega
  refine ⟨a, b, ⟨b1, ?_, hpa, hpb, fun k => hone _ (a2 k), fun k => hone _ (b3 k), ?_, ?_, ?_, ?_⟩⟩
  · intro k
    by_contra h
    have := a3 (k + 1) (b k) (by omega)
    rw [b2] at this; push_cast at this; omega
  · intro k t h1 h2
    have := b4 k t h1 h2
    simp only [hv] at this; omega
  · intro k s
    have hab : a k < b (k + s) := by
      have hmono : ∀ s, a k ≤ a (k + s) := by
        intro s
        induction s with
        | zero => simp
        | succ s ih =>
          have h1 := b1 (k + s)
          have h2 : b (k + s) ≤ a (k + s + 1) := by
            by_contra h
            have := a3 (k + s + 1) (b (k + s)) (by omega)
            rw [b2] at this; push_cast at this; omega
          rw [← add_assoc]; omega
      exact lt_of_le_of_lt (hmono s) (b1 _)
    obtain ⟨N, hN⟩ : ∃ N, b (k + s) + 1 = a k + N := ⟨b (k + s) + 1 - a k, by omega⟩
    have h1 := walk_succ v (b (k + s))
    rw [b2, b3, hN, hwalk] at h1
    have h2 := a1 k
    rw [hwalk] at h2
    have h3 := four_sum hX hX4 N (a k)
    have h4 := four_sum hY hY4 N (a k)
    have n1 : ∑ i ∈ range (a k + N), (X i + Y i) = a k + N + (k + s) + 2 := by omega
    have n2 : ∑ i ∈ range (a k), (X i + Y i) = a k + k := by omega
    rw [sum_add_distrib] at n1 n2
    omega
  · intro k; have := a1 k; rw [hwalk] at this; omega
  · intro k; have := b2 k; rw [hwalk] at this; omega

/-- The conditions of the interval lemma: `r`, `r'` intervals, and no interval of one edge starts
`1, .., L` places after an interval of the other ends. -/
structure Two (c L r r' : ℕ) (a b a' b' : ℕ → ℕ) : Prop where
  lt : ∀ k, a k < b k
  le : ∀ k, b k ≤ a (k + 1)
  pb : ∀ k, b (k + r) = b k + c
  span : ∀ k s, a k + 2 * s ≤ b (k + s)
  lt' : ∀ k, a' k < b' k
  le' : ∀ k, b' k ≤ a' (k + 1)
  pa' : ∀ k, a' (k + r') = a' k + c
  span' : ∀ k s, a' k + 2 * s ≤ b' (k + s)
  g : ∀ j k, b k < a' j → b k + L < a' j
  g' : ∀ j k, b' j < a k → b' j + L < a k

namespace Two

variable {c L r r' : ℕ} {a b a' b' : ℕ → ℕ}

theorem mono_b (h : Two c L r r' a b a' b') (k n : ℕ) : b k + n ≤ b (k + n) := by
  induction n with
  | zero => simp
  | succ n ih => have := h.le (k + n); have := h.lt (k + n + 1); rw [← add_assoc k]; omega

theorem mono_a' (h : Two c L r r' a b a' b') (k n : ℕ) : a' k + n ≤ a' (k + n) := by
  induction n with
  | zero => simp
  | succ n ih => have := h.le' (k + n); have := h.lt' (k + n); rw [← add_assoc k]; omega

/-- one block: `s+1` starts of `f`, then `s'+1` ends of `e` -/
theorem block (h : Two c L r r' a b a' b') (hL : 3 ≤ L) {j k s s' : ℕ} (h1 : a' (j + s) ≤ b k) :
    a' j + s + s' ≤ b (k + s') ∧ a' j + 2 * (s + s') ≤ b (k + s') + 2 ∧
      (2 ≤ s → 1 ≤ s' → a' j + 2 * (s + s') + L ≤ b (k + s') + 5) ∧
      (1 ≤ s → 2 ≤ s' → a' j + 2 * (s + s') + L ≤ b (k + s') + 5) := by
  have m1 := h.mono_a' j s
  have m2 := h.mono_b k s'
  -- spans
  have sF : ∀ n, n + 1 ≤ s → a' j + 2 * n ≤ b' (j + n) ∧ b' (j + n) ≤ a' (j + s) - (s - n - 1) := by
    intro n hn
    refine ⟨h.span' j n, ?_⟩
    have := h.le' (j + n)
    have := h.mono_a' (j + n + 1) (s - n - 1)
    rw [show j + n + 1 + (s - n - 1) = j + s by omega] at this
    omega
  have sE : ∀ n, 1 ≤ n → n ≤ s' → a (k + n) + 2 * (s' - n) ≤ b (k + s') ∧ b k + (n - 1) ≤ a (k + n) := by
    intro n hn1 hn
    have := h.span (k + n) (s' - n)
    rw [show k + n + (s' - n) = k + s' by omega] at this
    refine ⟨this, ?_⟩
    have := h.le (k + n - 1)
    rw [show k + n - 1 + 1 = k + n by omega] at this
    have := h.mono_b k (n - 1)
    rw [show k + (n - 1) = k + n - 1 by omega] at this
    omega
  refine ⟨by omega, ?_, ?_, ?_⟩
  · -- general bound
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · rcases Nat.eq_zero_or_pos s' with rfl | hs'
      · simp only [Nat.add_zero] at *; omega
      · have := sE 1 le_rfl hs'; simp only [Nat.add_zero] at *; omega
    · have f1 := sF (s - 1) (by omega)
      rcases Nat.eq_zero_or_pos s' with rfl | hs'
      · simp only [Nat.add_zero] at *; omega
      · have e1 := sE 1 le_rfl hs'
        by_cases hs1 : s = 1 ∧ s' = 1
        · obtain ⟨rfl, rfl⟩ := hs1; omega
        · rcases (show 2 ≤ s ∨ 2 ≤ s' by omega) with hs2 | hs2
          · have f2 := sF (s - 2) (by omega)
            have g1 := h.g' (j + (s - 2)) (k + 1)
            omega
          · have e2 := sE 2 (by omega) hs2
            have g1 := h.g' (j + (s - 1)) (k + 1)
            have g2 := h.g' (j + (s - 1)) (k + 2)
            omega
  · intro hs hs'
    have f1 := sF (s - 1) (by omega)
    have f2 := sF (s - 2) (by omega)
    have e1 := sE 1 le_rfl hs'
    have g1 := h.g' (j + (s - 2)) (k + 1)
    have g2 := h.g' (j + (s - 1)) (k + 1)
    omega
  · intro hs hs'
    have f1 := sF (s - 1) (by omega)
    have e1 := sE 1 le_rfl (by omega)
    have e2 := sE 2 (by omega) hs'
    have g1 := h.g' (j + (s - 1)) (k + 1)
    have g2 := h.g' (j + (s - 1)) (k + 2)
    omega

/-- an arc from a start of `f` to an end of `e` is one block, or a block, a hole and an arc -/
theorem split (h : Two c L r r' a b a' b') {j k s s' : ℕ} (h1 : a' j ≤ b k)
    (h2 : a' (j + s) ≤ b (k + s')) :
    a' (j + s) ≤ b k ∨ ∃ i i', i < s ∧ i' < s' ∧ a' (j + i) ≤ b k ∧
      b (k + i') + L < a' (j + i + 1) ∧ a' (j + i + 1) ≤ b (k + i' + 1) := by
  classical
  by_cases h3 : a' (j + s) ≤ b k
  · exact Or.inl h3
  right
  have hex : ∃ i, b k < a' (j + i) := ⟨s, by omega⟩
  have hi := Nat.find_spec hex
  have hi' := fun m => Nat.find_min (m := m) hex
  have hi2 := Nat.find_min' hex (show b k < a' (j + s) by omega)
  set i := Nat.find hex
  have hi0 : i ≠ 0 := by intro h0; rw [h0] at hi; simp at hi; omega
  have hex2 : ∃ i', a' (j + i) ≤ b (k + i') := by
    refine ⟨s', ?_⟩
    have := h.mono_a' (j + i) (s - i)
    rw [show j + i + (s - i) = j + s by omega] at this
    omega
  have hj := Nat.find_spec hex2
  have hj' := fun m => Nat.find_min (m := m) hex2
  have hj2 : Nat.find hex2 ≤ s' := by
    refine Nat.find_min' hex2 ?_
    have := h.mono_a' (j + i) (s - i)
    rw [show j + i + (s - i) = j + s by omega] at this
    omega
  set i' := Nat.find hex2
  have hj0 : i' ≠ 0 := by intro h0; rw [h0] at hj; simp at hj; omega
  refine ⟨i - 1, i' - 1, by omega, by omega, ?_, ?_, ?_⟩
  · have := hi' (i - 1) (by omega); omega
  · rw [show j + (i - 1) + 1 = j + i by omega]
    have := hj' (i' - 1) (by omega)
    exact h.g _ _ (by omega)
  · rw [show j + (i - 1) + 1 = j + i by omega, show k + (i' - 1) + 1 = k + i' by omega]
    exact hj

/-- arcs with `B+1` blocks -/
theorem arc (h : Two c L r r' a b a' b') (hL : 4 ≤ L) : ∀ (s s' j k : ℕ), a' j ≤ b k →
    a' (j + s) ≤ b (k + s') → ∃ B : ℕ, (s + s' + B * (L - 1) : ℤ) ≤ b (k + s') - a' j ∧
      (2 * (s + s') + B * (L - 5) : ℤ) ≤ b (k + s') - a' j + 2 := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro s' j k h1 h2
    rcases h.split h1 h2 with h3 | ⟨i, i', hi, hi', h4, h5, h6⟩
    · have := h.block (by omega) (s' := s') h3
      exact ⟨0, by push_cast; omega, by push_cast; omega⟩
    · have hb := h.block (by omega) (s' := i') h4
      obtain ⟨B, hB1, hB2⟩ := ih (s - i - 1) (by omega) (s' - i' - 1) (j + i + 1) (k + i' + 1) h6
        (by rw [show j + i + 1 + (s - i - 1) = j + s by omega,
              show k + i' + 1 + (s' - i' - 1) = k + s' by omega]; exact h2)
      rw [show k + i' + 1 + (s' - i' - 1) = k + s' by omega] at hB1 hB2
      have c1 : ((s - i - 1 : ℕ) : ℤ) = s - i - 1 := by omega
      have c2 : ((s' - i' - 1 : ℕ) : ℤ) = s' - i' - 1 := by omega
      rw [c1, c2] at hB1 hB2
      refine ⟨B + 1, ?_, ?_⟩
      · push_cast; rw [add_mul]; omega
      · push_cast; rw [add_mul]; omega

/-- there is a hole: the first start of `f` after an end of `e` -/
theorem hole (h : Two c L r r' a b a' b') : ∃ j k, a' j ≤ b k ∧ b k + L < a' (j + 1) ∧
    a' (j + 1) ≤ b (k + 1) := by
  classical
  have hm := h.mono_b 0 (a' 0)
  simp only [Nat.zero_add] at hm
  obtain ⟨K, hK⟩ : ∃ K, a' 0 ≤ b K := ⟨a' 0, by omega⟩
  have hex : ∃ i, b K < a' (0 + i) := ⟨b K + 1, by have := h.mono_a' 0 (b K + 1); omega⟩
  have hi := Nat.find_spec hex
  have hi' := fun m => Nat.find_min (m := m) hex
  set i := Nat.find hex
  have hi0 : i ≠ 0 := by intro h0; rw [h0] at hi; simp at hi; omega
  have hex2 : ∃ i', a' (0 + i) ≤ b (K + i') := ⟨a' (0 + i), by
    have := h.mono_b K (a' (0 + i)); omega⟩
  have hj := Nat.find_spec hex2
  have hj' := fun m => Nat.find_min (m := m) hex2
  set i' := Nat.find hex2
  have hj0 : i' ≠ 0 := by intro h0; rw [h0, Nat.add_zero] at hj; omega
  have q1 := hi' (i - 1) (by omega)
  have q2 := hj' (i' - 1) (by omega)
  have q3 := h.mono_b K (i' - 1)
  refine ⟨i - 1, K + (i' - 1), ?_, ?_, ?_⟩
  · rw [Nat.zero_add] at q1; omega
  · rw [show i - 1 + 1 = 0 + i by omega]; exact h.g _ _ (by omega)
  · rw [show i - 1 + 1 = 0 + i by omega, show K + (i' - 1) + 1 = K + i' by omega]; exact hj

/-- **The interval lemma**, `m + 1` blocks. -/
theorem main (h : Two c L r r' a b a' b') (hL : 4 ≤ L) (hr : 2 ≤ r) (hr' : 2 ≤ r')
    (h5 : 5 ≤ r + r') :
    2 * (r + r') + 2 * L ≤ c + 8 ∨ ∃ m : ℕ, 2 ≤ m ∧ (r + r' + m * (L - 1) : ℤ) ≤ c ∧
      (2 * (r + r') + m * (L - 5) : ℤ) ≤ c := by
  obtain ⟨j, k, h1, h2, h3⟩ := h.hole
  have h4 : a' (j + 1 + (r' - 1)) ≤ b (k + 1 + (r - 1)) := by
    rw [show j + 1 + (r' - 1) = j + r' by omega, show k + 1 + (r - 1) = k + r by omega, h.pa', h.pb]
    omega
  have hbc : b (k + 1 + (r - 1)) = b k + c := by rw [show k + 1 + (r - 1) = k + r by omega, h.pb]
  rcases h.split h3 h4 with h6 | ⟨i, i', hi, hi', h7, h8, h9⟩
  · left
    obtain ⟨-, -, b1, b2⟩ := h.block (by omega) (s' := r - 1) h6
    rcases (show 3 ≤ r' ∨ 3 ≤ r by omega) with h7 | h7
    · have := b1 (by omega) (by omega); omega
    · have := b2 (by omega) (by omega); omega
  · right
    have hb := h.block (by omega) (s' := i') h7
    obtain ⟨B, hB1, hB2⟩ := h.arc hL (r' - 1 - i - 1) (r - 1 - i' - 1) (j + 1 + i + 1)
      (k + 1 + i' + 1) h9
      (by rw [show j + 1 + i + 1 + (r' - 1 - i - 1) = j + 1 + (r' - 1) by omega,
            show k + 1 + i' + 1 + (r - 1 - i' - 1) = k + 1 + (r - 1) by omega]; exact h4)
    rw [show k + 1 + i' + 1 + (r - 1 - i' - 1) = k + 1 + (r - 1) by omega, hbc] at hB1 hB2
    have c1 : ((r' - 1 - i - 1 : ℕ) : ℤ) = r' - i - 2 := by omega
    have c2 : ((r - 1 - i' - 1 : ℕ) : ℤ) = r - i' - 2 := by omega
    rw [c1, c2] at hB1 hB2
    refine ⟨B + 2, by omega, ?_, ?_⟩
    · push_cast; rw [add_mul]; omega
    · push_cast; rw [add_mul]; omega

/-- The form used most. -/
theorem main5 (h : Two c L r r' a b a' b') (hL : 5 ≤ L) (hr : 3 ≤ r) (hr' : 3 ≤ r') :
    2 * (r + r') + 2 * L ≤ c + 10 := by
  rcases h.main (by omega) (by omega) (by omega) (by omega) with h1 | ⟨m, hm, _, h2⟩
  · omega
  · have : (2 : ℤ) * (L - 5) ≤ m * (L - 5) := by
      apply mul_le_mul_of_nonneg_right <;> omega
    omega

/-- **Two intervals each**: if `L` is about half of `c`, one place is an end of all four. -/
theorem main22 (h : Two c L 2 2 a b a' b') (hc : c < 2 * L + 2) :
    ∃ j k, b' j = b k ∧ a' (j + 1) = b k ∧ a (k + 1) = b k := by
  obtain ⟨j, k, h1, h2, h3⟩ := h.hole
  have pb := h.pb k
  have pa := h.pa' j
  have l1 := h.lt' (j + 1)
  have l2 := h.le' (j + 1)
  have l3 := h.le (k + 1)
  have l4 := h.lt (k + 2)
  simp only [add_assoc, Nat.reduceAdd] at l2 l3
  by_cases h6 : b (k + 1) < a' (j + 2)
  · have := h.g _ _ h6
    omega
  · by_cases h7 : b' (j + 1) < a (k + 2)
    · have := h.g' _ _ h7
      omega
    · exact ⟨j + 1, k + 1, by omega, by simp only [add_assoc, Nat.reduceAdd]; omega,
        by simp only [add_assoc, Nat.reduceAdd]; omega⟩

end Two

end Posa
