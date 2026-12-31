import conjectures.shuffle_sorting.Balance

/-! One step keeps strangers rare. -/

namespace ShuffleSort

open Finset

variable {W : Type} [Fintype W]

/-- Sum over the bags of one level. -/
lemma card_by_idx (lev idx : W → ℕ) (i : ℕ) (q : ℕ → Prop) [DecidablePred q] (r r' : W → Prop) [DecidablePred r] [DecidablePred r'] (C : ℕ)
    (h : ∀ a, q a → #{w | lev w = i ∧ idx w = a ∧ r w} * C ≤ #{w | lev w = i ∧ idx w = a ∧ r' w}) :
    #{w | lev w = i ∧ q (idx w) ∧ r w} * C ≤ #{w | lev w = i ∧ q (idx w) ∧ r' w} := by
  classical
  have key : ∀ (s : W → Prop) [DecidablePred s], #{w | lev w = i ∧ q (idx w) ∧ s w} =
      ∑ a ∈ (univ.image idx), if q a then #{w | lev w = i ∧ idx w = a ∧ s w} else 0 := by
    intro s _
    rw [card_eq_sum_card_fiberwise (f := idx) (t := univ.image idx) (fun w _ => by simp)]
    refine sum_congr rfl fun a _ => ?_
    split_ifs with hq
    · rw [filter_filter]; congr 1; ext w; simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, h4, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2 ▸ hq, h3⟩, h2⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro w hw h1
      simp only [mem_filter, mem_univ, true_and] at hw
      exact hq (h1 ▸ hw.2.1)
  rw [key r, key r', sum_mul]
  refine sum_le_sum fun a _ => ?_
  split_ifs with hq
  · exact h a hq
  · simp

/-- What the ones do in one step. -/
structure StepL (B N t : ℕ) (F F' : (W → Bool) → W → Bool) (lev idx lev' idx' : W → ℕ) (size : ℕ → ℕ) : Prop where
  move : ∀ w, (lev' w + 1 = lev w ∧ idx' w = idx w / B) ∨ (lev' w = lev w + 1 ∧ ∃ e < B, idx' w = idx w * B + e)
  ones : ∀ x i a, #{w | lev w = i ∧ idx w = a ∧ F' x w = true} = #{w | lev w = i ∧ idx w = a ∧ F x w = true}
  few : ∀ x i a, 0 < i → #{w | lev w = i ∧ idx w = a ∧ F x w = true} * B ^ (t + 10) ≤ N * B ^ (5 * i) →
    #{w | lev w = i ∧ idx w = a ∧ F' x w = true ∧ lev' w = i + 1} * B ^ 6 ≤ #{w | lev w = i ∧ idx w = a ∧ F x w = true}
  split : ∀ i a, ∃ extra, extra * B ^ (t + 8) ≤ 5 * N * B ^ (5 * i) ∧ ∀ x c, c ≤ B →
    B * #{w | lev w = i ∧ idx w = a ∧ F' x w = true ∧ lev' w = i + 1 ∧ idx' w < a * B + c} ≤
      B * extra + (c * size i - B * #{w | lev w = i ∧ F x w = false ∧ idx w = a})

theorem step_left {B N t : ℕ} {F F' : (W → Bool) → W → Bool} {lev idx lev' idx' : W → ℕ} {size : ℕ → ℕ}
    (hg : Geo B N t lev idx size) (hB : 1000 ≤ B) (hN : Fintype.card W = N) (hN0 : 0 < N) (hdvd : B ^ (t + 1) ∣ N)
    (hmono : ∀ x y, x ≤ y → F x ≤ F y) (hz : ∀ x, zr (F x) = zr x)
    (hs : StepL B N t F F' lev idx lev' idx' size) (hL : SL B N t F lev idx) (hR : SR B N t F lev idx) :
    SL B N (t + 1) F' lev' idx' := by
  classical
  intro x i k hki
  have hB0 : 0 < B := by omega
  set ρ := zr x with hρ
  -- wires that came from below
  set A1 : Finset W := {w | lev w = i + 1 ∧ (idx w / B ^ (k + 1) + 1) * B ^ (k + 1) * N ≤ ρ * B ^ (i + 1) ∧ F' x w = true} with hA1
  have h1 : #A1 * B ^ (t + 10 + 9 * (k + 1)) ≤ N * B ^ (5 * (i + 1)) := by
    have h2 := card_by_idx lev idx (i + 1) (fun a => (a / B ^ (k + 1) + 1) * B ^ (k + 1) * N ≤ ρ * B ^ (i + 1)) (fun w => F' x w = true) (fun w => F x w = true) 1
      (fun a _ => by rw [mul_one]; exact (hs.ones x (i + 1) a).le)
    rw [mul_one] at h2
    refine le_trans (Nat.mul_le_mul_right _ (h2.trans (le_of_eq ?_))) (hL x (i + 1) (k + 1) (by omega))
    congr 1; ext w; simp only [mem_filter, mem_univ, true_and]; tauto
  -- wires that came from a parent that is left of the border
  have hpar : ∀ j k', k' ≤ j → #{w | lev w = j ∧ (idx w / B ^ k' + 1) * B ^ k' * N ≤ ρ * B ^ j ∧ (F' x w = true ∧ lev' w = j + 1)} * B ^ (t + 16 + 9 * k') ≤
      N * B ^ (5 * j) := by
    intro j k' hk'
    have hLj := hL x j k' hk'
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · -- the root is left only when there are no ones
      obtain rfl : k' = 0 := by omega
      subst hj0
      have h3 : #{w | lev w = 0 ∧ (idx w / B ^ 0 + 1) * B ^ 0 * N ≤ ρ * B ^ 0 ∧ (F' x w = true ∧ lev' w = 0 + 1)} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        rintro w - ⟨h4, h5, h6, _⟩
        have h7 := hg.idx_lt w
        rw [h4, pow_zero] at h7
        have h8 : idx w = 0 := by omega
        rw [h8] at h5
        simp only [pow_zero, Nat.div_one, zero_add, mul_one, one_mul] at h5
        have h9 := hs.ones x 0 0
        have h10 : #{w | lev w = 0 ∧ idx w = 0 ∧ F x w = true} = 0 := by
          have h11 := zr_add_on (F x)
          rw [hz, hN] at h11
          have h12 : on (F x) = 0 := by omega
          rw [on, card_eq_zero, filter_eq_empty_iff] at h12
          rw [card_eq_zero, filter_eq_empty_iff]
          exact fun u hu h => h12 hu h.2.2
        rw [h10, card_eq_zero, filter_eq_empty_iff] at h9
        exact h9 (mem_univ w) ⟨h4, h8, h6⟩
      rw [h3]; simp
    have h2 := card_by_idx lev idx j (fun a => (a / B ^ k' + 1) * B ^ k' * N ≤ ρ * B ^ j) (fun w => F' x w = true ∧ lev' w = j + 1) (fun w => F x w = true) (B ^ 6)
      (fun a ha => by
        refine hs.few x j a hj0 (le_trans ?_ hLj)
        refine Nat.mul_le_mul (card_le_card fun w hw => ?_) (Nat.pow_le_pow_right hB0 (by omega))
        simp only [mem_filter, mem_univ, true_and] at hw ⊢
        refine ⟨hw.1, hw.2.2, ?_⟩
        rw [hw.2.1]; exact ha)
    calc _ = #{w | lev w = j ∧ (idx w / B ^ k' + 1) * B ^ k' * N ≤ ρ * B ^ j ∧ (F' x w = true ∧ lev' w = j + 1)} * B ^ 6 * B ^ (t + 10 + 9 * k') := by
          rw [mul_assoc, ← pow_add]; congr 2; omega
      _ ≤ _ * B ^ (t + 10 + 9 * k') := Nat.mul_le_mul_right _ h2
      _ ≤ _ := by
          refine le_trans (Nat.mul_le_mul_right _ (le_of_eq ?_)) hLj
          congr 1; ext w; simp only [mem_filter, mem_univ, true_and]; tauto
  set A : Finset W := {w | lev' w = i ∧ F' x w = true ∧ (idx' w / B ^ k + 1) * B ^ k * N ≤ ρ * B ^ i} with hA
  have hY : 0 < N * B ^ (5 * i) := by positivity
  have hup : ∀ w ∈ A, lev' w + 1 = lev w → idx' w = idx w / B → w ∈ A1 := by
    intro w hw h3 h4
    simp only [hA, mem_filter, mem_univ, true_and] at hw
    simp only [hA1, mem_filter, mem_univ, true_and]
    refine ⟨by omega, ?_, hw.2.1⟩
    have h5 : idx w / B ^ (k + 1) = idx' w / B ^ k := by rw [h4, Nat.div_div_eq_div_mul, pow_succ']
    rw [h5]
    calc (idx' w / B ^ k + 1) * B ^ (k + 1) * N = (idx' w / B ^ k + 1) * B ^ k * N * B := by ring
      _ ≤ ρ * B ^ i * B := Nat.mul_le_mul_right _ hw.2.2
      _ = _ := by ring
  have hA1' : B * (#A1 * B ^ (t + 1 + 10 + 9 * k)) * B ^ 2 ≤ N * B ^ (5 * i) := by
    refine Nat.le_of_mul_le_mul_right (c := B ^ 5) ?_ (by positivity)
    calc _ = #A1 * B ^ (t + 10 + 9 * (k + 1)) := by
          rw [show t + 10 + 9 * (k + 1) = (t + 1 + 10 + 9 * k) + 8 by ring, pow_add]; ring
      _ ≤ _ := h1
      _ = _ := by rw [show 5 * (i + 1) = 5 * i + 5 by ring, pow_add]; ring
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · -- all bags left of the border
    subst hk0
    simp only [pow_zero, Nat.div_one, mul_one, mul_zero, add_zero] at *
    rcases Nat.eq_zero_or_pos i with hi | hi
    · have h2 : A ⊆ A1 := by
        intro w hw
        have h3 := hw
        simp only [hA, mem_filter, mem_univ, true_and] at h3
        rcases hs.move w with h4 | h4
        · exact hup w hw h4.1 h4.2
        · omega
      have h3 : #A * B ^ (t + 1 + 10) ≤ #A1 * B ^ (t + 1 + 10) := Nat.mul_le_mul_right _ (card_le_card h2)
      have h4 : #A1 * B ^ (t + 1 + 10) ≤ B * (#A1 * B ^ (t + 1 + 10)) * B ^ 2 := by
        calc _ = 1 * (#A1 * B ^ (t + 1 + 10)) * 1 := by ring
          _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ hB0) (Nat.one_le_pow _ _ hB0)
      omega
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    set A2 : Finset W := {w | lev w = j ∧ (idx w + 1) * N ≤ ρ * B ^ j ∧ (F' x w = true ∧ lev' w = j + 1)} with hA2
    have h2 := hpar j 0 (Nat.zero_le _)
    simp only [pow_zero, Nat.div_one, mul_one, mul_zero, add_zero] at h2
    rw [← hA2] at h2
    set a0 := ρ * B ^ j / N with ha0
    set A3 : Finset W := {w | lev w = j ∧ idx w = a0 ∧ F' x w = true ∧ lev' w = j + 1 ∧ (idx' w + 1) * N ≤ ρ * B ^ (j + 1)} with hA3
    have hsub : A ⊆ A1 ∪ (A2 ∪ A3) := by
      intro w hw
      have h3 := hw
      simp only [hA, mem_filter, mem_univ, true_and] at h3
      rcases hs.move w with h4 | ⟨h4, e, he, h5⟩
      · exact mem_union_left _ (hup w hw h4.1 h4.2)
      · refine mem_union_right _ ?_
        have h6 : lev w = j := by omega
        by_cases h7 : (idx w + 1) * N ≤ ρ * B ^ j
        · refine mem_union_left _ ?_
          simp only [hA2, mem_filter, mem_univ, true_and]
          exact ⟨h6, h7, h3.2.1, h3.1⟩
        · refine mem_union_right _ ?_
          simp only [hA3, mem_filter, mem_univ, true_and]
          refine ⟨h6, ?_, h3.2.1, h3.1, h3.2.2⟩
          have h8 : idx w * N ≤ ρ * B ^ j := by
            refine Nat.le_of_mul_le_mul_right ?_ hB0
            calc idx w * N * B = idx w * B * N := by ring
              _ ≤ (idx' w + 1) * N := Nat.mul_le_mul_right _ (by omega)
              _ ≤ _ := h3.2.2
              _ = _ := by ring
          rw [ha0]
          symm
          rw [Nat.div_eq_iff hN0]
          rw [add_mul, one_mul] at h7
          omega
    have hc1 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
    -- the critical parent
    have h3 : #A3 * B ^ (t + 8) ≤ 17 * (N * B ^ (5 * j)) := by
      rcases A3.eq_empty_or_nonempty with he | ⟨w0, hw0⟩
      · rw [he]; simp
      simp only [hA3, mem_filter, mem_univ, true_and] at hw0
      have hjt : j ≤ t := hw0.1 ▸ hg.lev_le w0
      have ha0lt : a0 < B ^ j := by have := hg.idx_lt w0; rw [hw0.1, hw0.2.1] at this; exact this
      have hpar2 : (t + j) % 2 = 0 := by
        by_contra hcon
        have h4 := hg.card j a0 ha0lt
        rw [hg.odd j (by omega), card_eq_zero, filter_eq_empty_iff] at h4
        exact h4 (mem_univ w0) ⟨hw0.1, hw0.2.1⟩
      set c := ρ * B ^ (j + 1) / N - a0 * B with hc
      have hq1 : a0 * B ≤ ρ * B ^ (j + 1) / N := by
        rw [Nat.le_div_iff_mul_le hN0]
        calc a0 * B * N = a0 * N * B := by ring
          _ ≤ ρ * B ^ j * B := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
          _ = _ := by ring
      have hq2 : ρ * B ^ (j + 1) / N = a0 * B + c := by omega
      have hcB : c ≤ B := by
        have h5 : ρ * B ^ (j + 1) / N < (a0 + 1) * B := by
          rw [Nat.div_lt_iff_lt_mul hN0]
          have := Nat.lt_div_mul_add hN0 (a := ρ * B ^ j)
          calc ρ * B ^ (j + 1) = ρ * B ^ j * B := by ring
            _ < (a0 * N + N) * B := Nat.mul_lt_mul_of_pos_right this hB0
            _ = _ := by ring
        rw [add_mul, one_mul] at h5
        omega
      -- the border between two children
      obtain ⟨q, hq⟩ : B ^ (j + 1) ∣ N := (pow_dvd_pow B (by omega)).trans hdvd
      have hq0 : 0 < q := by
        rcases Nat.eq_zero_or_pos q with h | h
        · rw [h] at hq; omega
        · exact h
      have hρ' : (a0 * B + c) * q ≤ ρ := by
        refine Nat.le_of_mul_le_mul_right ?_ (show 0 < B ^ (j + 1) by positivity)
        calc (a0 * B + c) * q * B ^ (j + 1) = (a0 * B + c) * N := by rw [hq]; ring
          _ ≤ _ := by rw [← hq2]; exact Nat.div_mul_le_self _ _
      obtain ⟨x', hx', hzx'⟩ := exists_above x _ hρ'
      have hbal := balance hg hB hN hN0 hz hR x' j a0 c hpar2 hjt hcB (by rw [hzx', hq]; ring)
      have hzle : #{w | lev w = j ∧ F x' w = false ∧ idx w = a0} ≤ #{w | lev w = j ∧ F x w = false ∧ idx w = a0} := by
        refine card_le_card fun w hw => ?_
        simp only [mem_filter, mem_univ, true_and] at hw ⊢
        have := hmono _ _ hx' w
        rw [hw.2.1] at this
        exact ⟨hw.1, Bool.eq_false_of_le_false this, hw.2.2⟩
      obtain ⟨extra, hex, hsp⟩ := hs.split j a0
      have hsp2 := hsp x c hcB
      have hA3' : #A3 ≤ #{w | lev w = j ∧ idx w = a0 ∧ F' x w = true ∧ lev' w = j + 1 ∧ idx' w < a0 * B + c} := by
        refine card_le_card fun w hw => ?_
        simp only [hA3, mem_filter, mem_univ, true_and] at hw ⊢
        refine ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, ?_⟩
        rw [← hq2]
        exact (Nat.le_div_iff_mul_le hN0).2 hw.2.2.2.2
      set z := #{w | lev w = j ∧ F x w = false ∧ idx w = a0} with hzdef
      have hBR : (1000 : ℝ) ≤ B := by exact_mod_cast hB
      have hBpos : (0 : ℝ) < B := by linarith
      have e1 : (B : ℝ) * #A3 ≤ B * extra + (B * (12 * (N * B ^ (5 * j) : ℝ) / B ^ (t + 9))) := by
        have e2 : B * #A3 ≤ B * extra + (c * size j - B * z) := (Nat.mul_le_mul_left _ hA3').trans hsp2
        have e3 : (c : ℝ) * size j ≤ B * z + B * (12 * (N * B ^ (5 * j) : ℝ) / B ^ (t + 9)) := by
          have e4 : (c : ℝ) / B * size j ≤ z + 12 * (N * B ^ (5 * j) : ℝ) / B ^ (t + 9) := by
            refine hbal.trans ?_
            have : (#{w | lev w = j ∧ F x' w = false ∧ idx w = a0} : ℝ) ≤ z := by exact_mod_cast hzle
            linarith
          have e5 := mul_le_mul_of_nonneg_left e4 hBpos.le
          calc (c : ℝ) * size j = B * (c / B * size j) := by field_simp
            _ ≤ _ := e5
            _ = _ := by ring
        have e6 : 0 ≤ B * (12 * (N * B ^ (5 * j) : ℝ) / B ^ (t + 9)) := by positivity
        rcases le_total (c * size j) (B * z) with hle | hle
        · rw [Nat.sub_eq_zero_of_le hle] at e2
          have : (B : ℝ) * #A3 ≤ B * extra := by exact_mod_cast e2
          linarith
        · have e7 : B * #A3 + B * z ≤ B * extra + c * size j := by omega
          have : (B : ℝ) * #A3 + B * z ≤ B * extra + c * size j := by exact_mod_cast e7
          linarith
      have e8 : (#A3 : ℝ) ≤ extra + 12 * (N * B ^ (5 * j) : ℝ) / B ^ (t + 9) := by
        rw [← mul_add] at e1
        exact le_of_mul_le_mul_left e1 hBpos
      have e9 : (12 * (N * B ^ (5 * j) : ℝ) / B ^ (t + 9)) * B ^ (t + 8) ≤ 12 * (N * B ^ (5 * j)) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have : (B : ℝ) ^ (t + 8) ≤ B ^ (t + 9) := pow_le_pow_right₀ (by linarith) (by omega)
        gcongr
      have e10 : (extra : ℝ) * B ^ (t + 8) ≤ 5 * N * B ^ (5 * j) := by exact_mod_cast hex
      have e11 : (#A3 : ℝ) * B ^ (t + 8) ≤ 17 * (N * B ^ (5 * j)) := by
        calc (#A3 : ℝ) * B ^ (t + 8) ≤ (extra + 12 * (N * B ^ (5 * j) : ℝ) / B ^ (t + 9)) * B ^ (t + 8) := by gcongr
          _ = extra * B ^ (t + 8) + (12 * (N * B ^ (5 * j) : ℝ) / B ^ (t + 9)) * B ^ (t + 8) := by ring
          _ ≤ _ := by linarith
      exact_mod_cast e11
    -- add up
    set Y := N * B ^ (5 * (j + 1)) with hYdef
    have g2 : #A2 * B ^ (t + 1 + 10) * B ^ 10 ≤ Y := by
      calc _ = #A2 * B ^ (t + 16) * B ^ 5 := by ring
        _ ≤ N * B ^ (5 * j) * B ^ 5 := Nat.mul_le_mul_right _ h2
        _ = _ := by rw [hYdef]; ring
    have g3 : #A3 * B ^ (t + 1 + 10) * B ^ 2 ≤ 17 * Y := by
      calc _ = #A3 * B ^ (t + 8) * B ^ 5 := by ring
        _ ≤ 17 * (N * B ^ (5 * j)) * B ^ 5 := Nat.mul_le_mul_right _ h3
        _ = _ := by rw [hYdef]; ring
    have f1 : #A1 * B ^ (t + 1 + 10) * 1000 ≤ Y := by
      refine le_trans ?_ hA1'
      calc _ = 1000 * (#A1 * B ^ (t + 1 + 10)) * 1 := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ hB) (Nat.one_le_pow _ _ hB0)
    have f2 : #A2 * B ^ (t + 1 + 10) * 1000 ≤ Y := by
      refine le_trans (Nat.mul_le_mul_left _ ?_) g2
      calc 1000 ≤ B ^ 1 := by rw [pow_one]; exact hB
        _ ≤ _ := Nat.pow_le_pow_right hB0 (by norm_num)
    have f3 : #A3 * B ^ (t + 1 + 10) * 1000 ≤ 17 * Y := by
      refine le_trans (Nat.mul_le_mul_left _ ?_) g3
      calc 1000 ≤ B ^ 1 := by rw [pow_one]; exact hB
        _ ≤ _ := Nat.pow_le_pow_right hB0 (by norm_num)
    have f4 := Nat.mul_le_mul_right (B ^ (t + 1 + 10)) hc1
    rw [add_mul, add_mul] at f4
    omega
  · -- the parent has the same ancestor
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    set A2 : Finset W := {w | lev w = j ∧ (idx w / B ^ k + 1) * B ^ k * N ≤ ρ * B ^ j ∧ (F' x w = true ∧ lev' w = j + 1)} with hA2
    have h2 := hpar j k (by omega)
    rw [← hA2] at h2
    have hsub : A ⊆ A1 ∪ A2 := by
      intro w hw
      have h3 := hw
      simp only [hA, mem_filter, mem_univ, true_and] at h3
      rcases hs.move w with h4 | ⟨h4, e, he, h5⟩
      · exact mem_union_left _ (hup w hw h4.1 h4.2)
      · refine mem_union_right _ ?_
        simp only [hA2, mem_filter, mem_univ, true_and]
        refine ⟨by omega, ?_, h3.2.1, h3.1⟩
        have h6 : idx' w / B ^ (k + 1) = idx w / B ^ k := by
          rw [pow_succ', ← Nat.div_div_eq_div_mul, h5, mul_comm, Nat.mul_add_div hB0, Nat.div_eq_of_lt he, add_zero]
        refine Nat.le_of_mul_le_mul_right ?_ hB0
        calc (idx w / B ^ k + 1) * B ^ k * N * B = (idx' w / B ^ (k + 1) + 1) * B ^ (k + 1) * N := by rw [h6]; ring
          _ ≤ _ := h3.2.2
          _ = _ := by ring
    have hc1 := (card_le_card hsub).trans (card_union_le _ _)
    set Y := N * B ^ (5 * (j + 1)) with hYdef
    have g2 : #A2 * B ^ (t + 1 + 10 + 9 * (k + 1)) * B ≤ Y := by
      calc _ = #A2 * B ^ (t + 16 + 9 * k) * B ^ 5 := by
            rw [mul_assoc, ← pow_succ, mul_assoc, ← pow_add]; congr 2; ring
        _ ≤ N * B ^ (5 * j) * B ^ 5 := Nat.mul_le_mul_right _ h2
        _ = _ := by rw [hYdef]; ring
    have f1 : #A1 * B ^ (t + 1 + 10 + 9 * (k + 1)) * 1000 ≤ Y := by
      refine le_trans ?_ hA1'
      calc _ = 1000 * (#A1 * B ^ (t + 1 + 10 + 9 * (k + 1))) * 1 := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ hB) (Nat.one_le_pow _ _ hB0)
    have f2 : #A2 * B ^ (t + 1 + 10 + 9 * (k + 1)) * 1000 ≤ Y := (Nat.mul_le_mul_left _ hB).trans g2
    have f4 := Nat.mul_le_mul_right (B ^ (t + 1 + 10 + 9 * (k + 1))) hc1
    rw [add_mul] at f4
    omega

end ShuffleSort
