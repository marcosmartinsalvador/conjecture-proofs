import conjectures.meir_moser_squares.Bins

/-!
How many gaps can fall in one window of heights. A square of side `1/n` in a row of height `H` leaves a gap of height
`H - 1/n`. For different `n` these heights are far enough apart.
-/

namespace MeirMoser

open Finset

/-- The largest total width of gaps in the window `(b (K-3), b (K-19)]` that one label bin `k` can give. -/
noncomputable def gk (k K : ℕ) : ℝ :=
  if 36864 / (k : ℝ) ^ 4 < b (K - 19) ∧ b (K - 3) < 245760 / ((k : ℝ) - 19) ^ 4 then
    b (k - 15) * ((b (K - 19) - b (K - 3)) / b (k + 16) ^ 2 + 1) else 0

theorem gk_nonneg {k K : ℕ} (hk : 16 ≤ k) (hK : 20 ≤ K) : 0 ≤ gk k K := by
  unfold gk; split_ifs
  · have h1 := b_pos (show 1 ≤ k - 15 by omega)
    have h2 : b (K - 3) ≤ b (K - 19) := b_anti (by omega) (by omega)
    have h3 : 0 ≤ b (K - 19) - b (K - 3) := by linarith
    positivity
  · exact le_rfl

theorem b_sub_ge {i d : ℕ} (hi : 1 ≤ i) : d * (12288 / ((i + d : ℕ) : ℝ) ^ 4) ≤ b i - b (i + d) := by
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [b, b]; push_cast
  rw [mul_div_assoc', div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  have key : 3 * (d : ℝ) * i ^ 3 ≤ ((i + d) ^ 3 - i ^ 3) * (i + d) := by
    have : ((i + d : ℝ) ^ 3 - i ^ 3) * (i + d) - 3 * d * i ^ 3 = d ^ 2 * (6 * i ^ 2 + 4 * i * d + d ^ 2) := by ring
    have h : (0 : ℝ) ≤ d ^ 2 * (6 * i ^ 2 + 4 * i * d + d ^ 2) := by positivity
    linarith
  have h1 := mul_le_mul_of_nonneg_right key (show (0 : ℝ) ≤ 4096 * ((i : ℝ) + d) ^ 3 by positivity)
  nlinarith

theorem b_sub_le {i d : ℕ} (hi : 1 ≤ i) : b i - b (i + d) ≤ d * (12288 / (i : ℝ) ^ 4) := by
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [b, b]; push_cast
  rw [mul_div_assoc', div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  have key : ((i + d) ^ 3 - i ^ 3) * i ≤ 3 * (d : ℝ) * (i + d) ^ 3 := by
    have : 3 * (d : ℝ) * (i + d) ^ 3 - ((i + d : ℝ) ^ 3 - i ^ 3) * i = d ^ 2 * (6 * i ^ 2 + 8 * i * d + 3 * d ^ 2) := by ring
    have h : (0 : ℝ) ≤ d ^ 2 * (6 * i ^ 2 + 8 * i * d + 3 * d ^ 2) := by positivity
    linarith
  have h1 := mul_le_mul_of_nonneg_right key (show (0 : ℝ) ≤ 4096 * (i : ℝ) ^ 3 by positivity)
  nlinarith

/-- The gaps in a strip of height at most `b (k - 19)` with a label of bin `k` or before. -/
theorem gap_le {k n : ℕ} {H : ℝ} (hk : 20 ≤ k) (hn : 1 ≤ n) (hH : H ≤ b (k - 19)) (hn2 : n < L (k + 1)) :
    H - 1 / n < 245760 / ((k : ℝ) - 19) ^ 4 := by
  have h1 := (lt_L (by omega) hn).1 hn2
  have h2 := b_sub_le (i := k - 19) (d := 20) (by omega)
  rw [show k - 19 + 20 = k + 1 by omega, Nat.cast_sub (by omega)] at h2
  push_cast at h2
  have : (20 : ℝ) * (12288 / ((k : ℝ) - 19) ^ 4) = 245760 / ((k : ℝ) - 19) ^ 4 := by ring
  linarith

theorem inv_sub {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (h : m ≠ n) {β : ℝ} (hβ : 0 ≤ β) (h1 : β ≤ 1 / (m : ℝ)) (h2 : β ≤ 1 / (n : ℝ)) :
    β ^ 2 ≤ |1 / (m : ℝ) - 1 / n| := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h3 : (1 : ℝ) ≤ |(n : ℝ) - m| := by
    have : (1 : ℤ) ≤ |(n : ℤ) - m| := Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast h.symm))
    exact_mod_cast this
  rw [div_sub_div _ _ hm'.ne' hn'.ne', abs_div, one_mul, mul_one, abs_of_pos (by positivity : (0 : ℝ) < m * n)]
  calc β ^ 2 ≤ 1 / (m : ℝ) * (1 / n) := by rw [pow_two]; gcongr
    _ = 1 / ((m : ℝ) * n) := by field_simp
    _ ≤ _ := by gcongr

/-- **One row.** -/
theorem row_window {j k K : ℕ} {H : ℝ} (hH : 0 < H) (hj : bin H = j) (hj1 : 1000 ≤ j) (hK : 20 ≤ K) (hk1 : j + 4 ≤ k) (hk2 : k < j + 20)
    (S : Finset ℕ) (hS : S ⊆ Ico (L (j + 4)) (L (j + 20))) :
    ∑ n ∈ S, (if b (K - 3) < H - 1 / n ∧ H - 1 / n ≤ b (K - 19) then 1 / (n : ℝ) else 0) ≤ gk k K := by
  have hxz : b (K - 3) ≤ b (K - 19) := b_anti (by omega) (by omega)
  have hn1 : ∀ n ∈ S, 1 ≤ n ∧ 1 / (n : ℝ) ≤ b (j + 4) ∧ b (j + 20) < 1 / (n : ℝ) := fun n hn => by
    have h := mem_Ico.1 (hS hn)
    have h1 : 1 ≤ n := (L_pos (by omega)).trans h.1
    exact ⟨h1, (L_le (by omega) h1).1 h.1, (lt_L (by omega) h1).1 h.2⟩
  rw [← sum_filter]
  set F := S.filter (fun n : ℕ => b (K - 3) < H - 1 / n ∧ H - 1 / n ≤ b (K - 19)) with hF
  rcases F.eq_empty_or_nonempty with h0 | ⟨n, hn⟩
  · rw [h0, sum_empty]; exact gk_nonneg (by omega) hK
  have hb0 := b_pos (show 1 ≤ k + 16 by omega)
  have hreach : 36864 / (k : ℝ) ^ 4 < b (K - 19) ∧ b (K - 3) < 245760 / ((k : ℝ) - 19) ^ 4 := by
    obtain ⟨hnS, h1, h2⟩ := mem_filter.1 hn
    obtain ⟨a1, a2, a3⟩ := hn1 n hnS
    have a4 := b_bin_lt hH
    have a5 := le_b_bin hH (by omega)
    rw [hj] at a4 a5
    constructor
    · have h3 := b_sub_ge (i := j + 1) (d := 3) (by omega)
      rw [show j + 1 + 3 = j + 4 by omega] at h3
      have h4 : 12288 / (k : ℝ) ^ 4 ≤ 12288 / ((j + 4 : ℕ) : ℝ) ^ 4 := by
        have : ((j + 4 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk1
        gcongr
      have h5 : 36864 / (k : ℝ) ^ 4 = 3 * (12288 / (k : ℝ) ^ 4) := by ring
      push_cast at h3 h4
      linarith
    · have h3 := b_sub_le (i := j) (d := 20) (by omega)
      have h4 : 12288 / (j : ℝ) ^ 4 ≤ 12288 / ((k : ℝ) - 19) ^ 4 := by
        have h5 : (k : ℝ) - 19 ≤ j := by
          have : (k : ℝ) + 1 ≤ j + 20 := by exact_mod_cast hk2
          linarith
        have h6 : (0 : ℝ) < (k : ℝ) - 19 := by
          have : (1000 : ℝ) ≤ j := by exact_mod_cast hj1
          have : (j : ℝ) + 4 ≤ k := by exact_mod_cast hk1
          linarith
        gcongr
      have h5 : 245760 / ((k : ℝ) - 19) ^ 4 = 20 * (12288 / ((k : ℝ) - 19) ^ 4) := by ring
      push_cast at h3
      linarith
  have hc := card_separated F (fun n => H - 1 / (n : ℝ)) (δ := b (k + 16) ^ 2) (by positivity) hxz (fun a ha => (mem_filter.1 ha).2)
    (fun a ha c hc hac => by
      obtain ⟨a1, -, a3⟩ := hn1 a (mem_filter.1 ha).1
      obtain ⟨c1, -, c3⟩ := hn1 c (mem_filter.1 hc).1
      have h1 : b (k + 16) ≤ b (j + 20) := b_anti (by omega) (by omega)
      have h2 := inv_sub a1 c1 hac hb0.le (h1.trans a3.le) (h1.trans c3.le)
      have h3 : H - 1 / (a : ℝ) - (H - 1 / c) = -(1 / (a : ℝ) - 1 / c) := by ring
      rwa [h3, abs_neg])
  rw [gk, ite_eq_left hreach]
  calc ∑ n ∈ F, 1 / (n : ℝ) ≤ ∑ n ∈ F, b (k - 15) := sum_le_sum fun n hn =>
        (hn1 n (mem_filter.1 hn).1).2.1.trans (b_anti (by omega) (by omega))
    _ = F.card * b (k - 15) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hc (b_pos (by omega)).le

/-- **The default strips.** For a label of bin `k` the strips have the heights `b (k - 4 - d)`, `d < 16`. -/
theorem default_window {k K : ℕ} (hk : 1000 ≤ k) (hK : 20 ≤ K) :
    ∑ n ∈ Ico (L k) (L (k + 1)), ∑ d ∈ range 16,
      (if b (K - 3) < b (k - 4 - d) - 1 / n ∧ b (k - 4 - d) - 1 / n ≤ b (K - 19) then 1 / (n : ℝ) else 0) ≤ gk k K := by
  have hxz : b (K - 3) ≤ b (K - 19) := b_anti (by omega) (by omega)
  have hn1 : ∀ n ∈ Ico (L k) (L (k + 1)), 1 ≤ n ∧ 1 / (n : ℝ) ≤ b k ∧ b (k + 1) < 1 / (n : ℝ) := fun n hn => by
    have h := mem_Ico.1 hn
    have h1 : 1 ≤ n := (L_pos (by omega)).trans h.1
    exact ⟨h1, (L_le (by omega) h1).1 h.1, (lt_L (by omega) h1).1 h.2⟩
  rw [← sum_product' (Ico (L k) (L (k + 1))) (range 16)
    (fun n d => if b (K - 3) < b (k - 4 - d) - 1 / n ∧ b (k - 4 - d) - 1 / n ≤ b (K - 19) then 1 / (n : ℝ) else 0), ← sum_filter]
  set F := {p ∈ Ico (L k) (L (k + 1)) ×ˢ range 16 |
    b (K - 3) < b (k - 4 - p.2) - 1 / (p.1 : ℝ) ∧ b (k - 4 - p.2) - 1 / (p.1 : ℝ) ≤ b (K - 19)} with hF
  rcases F.eq_empty_or_nonempty with h0 | ⟨p, hp⟩
  · rw [h0, sum_empty]; exact gk_nonneg (by omega) hK
  have hb0 := b_pos (show 1 ≤ k + 16 by omega)
  have hk' : (1000 : ℝ) ≤ k := by exact_mod_cast hk
  have hreach : 36864 / (k : ℝ) ^ 4 < b (K - 19) ∧ b (K - 3) < 245760 / ((k : ℝ) - 19) ^ 4 := by
    obtain ⟨hpS, h1, h2⟩ := mem_filter.1 hp
    obtain ⟨hp1, hp2⟩ := mem_product.1 hpS
    rw [mem_range] at hp2
    obtain ⟨a1, a2, a3⟩ := hn1 _ hp1
    constructor
    · have h3 := b_sub_ge (i := k - 4) (d := 4) (by omega)
      rw [show k - 4 + 4 = k by omega] at h3
      have h4 : b (k - 4) ≤ b (k - 4 - p.2) := b_anti (by omega) (by omega)
      have h5 : 36864 / (k : ℝ) ^ 4 = 3 * (12288 / (k : ℝ) ^ 4) := by ring
      have h6 : (0 : ℝ) < 12288 / (k : ℝ) ^ 4 := by positivity
      push_cast at h3
      linarith
    · have h3 := gap_le (k := k) (n := p.1) (H := b (k - 4 - p.2)) (by omega) a1 (b_anti (by omega) (by omega)) (mem_Ico.1 hp1).2
      linarith
  have hsep : ∀ e e' : ℕ, e < e' → e' ≤ k - 4 → 1 ≤ e → b k - b (k + 1) + b (k + 16) ^ 2 ≤ b e - b e' := by
    intro e e' h1 h2 h3
    have h4 := b_sub_ge (i := k - 5) (d := 1) (by omega)
    have h5 := b_sub_le (i := k) (d := 1) (by omega)
    have h6 : b (k - 5) - b (k - 4) ≤ b e - b e' := by
      obtain ⟨i, hi⟩ : ∃ i, k - 5 = e + i := ⟨k - 5 - e, by omega⟩
      have h7 : b (e + 1) ≥ b e' := b_anti (by omega) (by omega)
      have h8 : ∀ i, b (e + i) - b (e + i + 1) ≤ b e - b (e + 1) := by
        intro i
        induction i with
        | zero => simp
        | succ i ih =>
          refine le_trans ?_ ih
          have c1 := b_sub_le (i := e + i + 1) (d := 1) (by omega)
          have c2 := b_sub_ge (i := e + i) (d := 1) (by omega)
          rw [show e + (i + 1) = e + i + 1 by omega]
          linarith
      have h9 := h8 i
      rw [show k - 4 = e + i + 1 by omega, hi]; linarith
    rw [show k - 5 + 1 = k - 4 by omega] at h4
    have h7 : b (k + 16) ^ 2 ≤ 12288 / ((k : ℝ) - 4) ^ 4 - 12288 / (k : ℝ) ^ 4 := by
      have h8 : b (k + 16) ≤ b k := b_anti (by omega) (by omega)
      have h9 : b (k + 16) ^ 2 ≤ b k ^ 2 := pow_le_pow_left₀ hb0.le h8 2
      refine h9.trans ?_
      obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (k : ℝ) - 4 := ⟨_, rfl⟩
      have hu1 : 900 ≤ u := by linarith
      have hu0 : 0 < u := by linarith
      rw [b, ← hu, show (k : ℝ) = u + 4 by linarith]
      have g1 : 12288 / (u + 4) ^ 4 * (1 + 16 / (u + 4)) ≤ 12288 / u ^ 4 := by
        rw [show 12288 / (u + 4) ^ 4 * (1 + 16 / (u + 4)) = 12288 * (u + 20) / (u + 4) ^ 5 by field_simp; ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have : (u + 20) * u ^ 4 ≤ (u + 4) ^ 5 := by
          have : (u + 4) ^ 5 - (u + 20) * u ^ 4 = 160 * u ^ 3 + 640 * u ^ 2 + 1280 * u + 1024 := by ring
          have : 0 ≤ 160 * u ^ 3 + 640 * u ^ 2 + 1280 * u + 1024 := by positivity
          linarith
        linarith
      have g2 : (4096 / (u + 4) ^ 3) ^ 2 ≤ 12288 / (u + 4) ^ 4 * (16 / (u + 4)) := by
        rw [show (4096 / (u + 4) ^ 3) ^ 2 = 16777216 / (u + 4) / (u + 4) ^ 5 by field_simp; norm_num,
          show 12288 / (u + 4) ^ 4 * (16 / (u + 4)) = 196608 / (u + 4) ^ 5 by field_simp; norm_num]
        gcongr
        rw [div_le_iff₀ (by positivity)]; linarith
      linarith
    have h8 : ((k - 4 : ℕ) : ℝ) = (k : ℝ) - 4 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [h8] at h4
    push_cast at h4 h5
    linarith
  have hc := card_separated F (fun p => b (k - 4 - p.2) - 1 / (p.1 : ℝ)) (δ := b (k + 16) ^ 2) (by positivity) hxz (fun a ha => (mem_filter.1 ha).2)
    (fun p hp r hr hpr => by
      obtain ⟨p1, p2⟩ := mem_product.1 (mem_filter.1 hp).1
      obtain ⟨r1, r2⟩ := mem_product.1 (mem_filter.1 hr).1
      rw [mem_range] at p2 r2
      obtain ⟨a1, a2, a3⟩ := hn1 _ p1
      obtain ⟨c1, c2, c3⟩ := hn1 _ r1
      rcases Nat.lt_trichotomy p.2 r.2 with h | h | h
      · have := hsep (k - 4 - r.2) (k - 4 - p.2) (by omega) (by omega) (by omega)
        rw [abs_sub_comm]
        refine le_trans ?_ (le_abs_self _)
        linarith
      · have h1 : b (k + 16) ≤ b (k + 1) := b_anti (by omega) (by omega)
        have h4 : p.1 ≠ r.1 := fun e => hpr (Prod.ext e h)
        have h2 := inv_sub a1 c1 h4 hb0.le (h1.trans a3.le) (h1.trans c3.le)
        have h3 : b (k - 4 - p.2) - 1 / (p.1 : ℝ) - (b (k - 4 - r.2) - 1 / r.1) = -(1 / (p.1 : ℝ) - 1 / r.1) := by rw [h]; ring
        rwa [h3, abs_neg]
      · have := hsep (k - 4 - p.2) (k - 4 - r.2) (by omega) (by omega) (by omega)
        refine le_trans ?_ (le_abs_self _)
        linarith)
  rw [gk, ite_eq_left hreach]
  calc ∑ p ∈ F, 1 / (p.1 : ℝ) ≤ ∑ p ∈ F, b (k - 15) := sum_le_sum fun p hp =>
        (hn1 _ (mem_product.1 (mem_filter.1 hp).1).1).2.1.trans (b_anti (by omega) (by omega))
    _ = F.card * b (k - 15) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hc (b_pos (by omega)).le

end MeirMoser
