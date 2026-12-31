import conjectures.shuffle_sorting.Num

/-! Gadget B with its numbers, for every input. -/

namespace ShuffleSort

open Finset

lemma exists_below {W : Type*} [Fintype W] (x : W → Bool) (t : ℕ) (h1 : zr x ≤ t) (h2 : t ≤ Fintype.card W) :
    ∃ x' ≤ x, zr x' = t := by
  classical
  obtain ⟨S, hS, hc⟩ := exists_superset_card_eq (s := ({w | x w = false} : Finset W)) h1 h2
  refine ⟨fun w => decide (w ∉ S), fun w => ?_, ?_⟩
  · by_cases h : w ∈ S
    · simp [h]
    · have : x w = true := by
        by_contra hcon
        exact h (hS (by simpa using hcon))
      simp [this]
  · rw [← hc]; unfold zr; congr 1; ext w; simp

lemma exists_above {W : Type*} [Fintype W] (x : W → Bool) (t : ℕ) (h1 : t ≤ zr x) :
    ∃ x' ≥ x, zr x' = t := by
  classical
  obtain ⟨S, hS, hc⟩ := exists_subset_card_eq (s := ({w | x w = false} : Finset W)) h1
  refine ⟨fun w => decide (w ∉ S), fun w => ?_, ?_⟩
  · by_cases h : w ∈ S
    · have := hS h
      simp only [mem_filter, mem_univ, true_and] at this
      simp [this]
    · simp [h]
  · rw [← hc]; unfold zr; congr 1; ext w; simp

/-- Two contents, one below the other, differ in few places. -/
lemma card_change {W : Type*} [Fintype W] {y y' : W → Bool} (h : y' ≤ y) : #{w | y w = true ∧ y' w = false} + zr y = zr y' := by
  classical
  unfold zr
  rw [← card_union_of_disjoint]
  · congr 1; ext w
    have := h w
    simp only [mem_union, mem_filter, mem_univ, true_and]
    cases hy : y w <;> cases hy' : y' w <;> simp_all
    have h5 := Bool.eq_false_of_le_false this
    simp at h5
  · rw [disjoint_filter]; intro w _ h1; simp [h1.1]

/-- From the borders to every input. -/
lemma split_all {W : Type} [Fintype W] {K T : ℕ} {F : (W → Bool) → W → Bool} (hF : Net K T F) (part : W → ℕ) (B s err : ℕ)
    (hn : B * s = Fintype.card W) (hs : ∀ a < B, #{w | part w = a} = s)
    (h : ∀ c ≤ B, ∀ x, zr x = c * s → #{w | F x w = false ∧ c ≤ part w} ≤ err) (c : ℕ) (hc : c ≤ B) (x : W → Bool) :
    #{w | F x w = true ∧ part w < c} ≤ err + (c * s - zr x) ∧ #{w | F x w = false ∧ c ≤ part w} ≤ err + (zr x - c * s) := by
  classical
  have hlow : #{w | part w < c} = c * s := by
    rw [card_eq_sum_card_fiberwise (f := part) (t := range c) (fun w hw => by simpa using hw)]
    rw [sum_congr rfl (g := fun _ => s)]
    · simp
    · intro a ha
      rw [mem_range] at ha
      rw [← hs a (by omega), filter_filter]
      congr 1; ext w; simp only [mem_filter, mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨by omega, h⟩
  have hones : ∀ x', zr x' = c * s → #{w | F x' w = true ∧ part w < c} ≤ err := by
    intro x' hx'
    have h1 := h c hc x' hx'
    have h2 := hF.zr x'
    have h3 : #{w | F x' w = false ∧ part w < c} + #{w | F x' w = false ∧ c ≤ part w} = zr (F x') := by
      unfold zr
      rw [← card_filter_add_card_filter_not (s := ({w | F x' w = false} : Finset W)) (fun w => part w < c), filter_filter, filter_filter]
      simp only [not_lt]
    have h4 : #{w | F x' w = true ∧ part w < c} + #{w | F x' w = false ∧ part w < c} = #{w | part w < c} := by
      rw [← card_filter_add_card_filter_not (s := ({w | part w < c} : Finset W)) (fun w => F x' w = true), filter_filter, filter_filter]
      simp only [Bool.not_eq_true, and_comm]
    omega
  have hcs : c * s ≤ Fintype.card W := by rw [← hn]; exact Nat.mul_le_mul_right _ hc
  rcases le_total (zr x) (c * s) with hle | hle
  · obtain ⟨x', hx', hz⟩ := exists_below x _ hle hcs
    have hm := hF.mono hx'
    constructor
    · have h1 : ({w | F x w = true ∧ part w < c} : Finset W) ⊆ ({w | F x' w = true ∧ part w < c} : Finset W) ∪ ({w | F x w = true ∧ F x' w = false} : Finset W) := by
        intro w hw
        simp only [mem_union, mem_filter, mem_univ, true_and] at hw ⊢
        cases h : F x' w <;> simp [hw]
      have h2 := (card_le_card h1).trans (card_union_le _ _)
      have h3 := card_change hm
      rw [hF.zr, hF.zr, hz] at h3
      have := hones x' hz
      omega
    · refine le_trans (card_le_card fun w hw => ?_) ((h c hc x' hz).trans (Nat.le_add_right _ _))
      simp only [mem_filter, mem_univ, true_and] at hw ⊢
      have := hm w
      rw [hw.1] at this
      exact ⟨Bool.eq_false_of_le_false this, hw.2⟩
  · obtain ⟨x', hx', hz⟩ := exists_above x _ hle
    have hm := hF.mono hx'
    constructor
    · refine le_trans (card_le_card fun w hw => ?_) ((hones x' hz).trans (Nat.le_add_right _ _))
      simp only [mem_filter, mem_univ, true_and] at hw ⊢
      have := hm w
      rw [hw.1] at this
      exact ⟨Bool.eq_true_of_true_le this, hw.2⟩
    · have h1 : ({w | F x w = false ∧ c ≤ part w} : Finset W) ⊆ ({w | F x' w = false ∧ c ≤ part w} : Finset W) ∪ ({w | F x' w = true ∧ F x w = false} : Finset W) := by
        intro w hw
        simp only [mem_union, mem_filter, mem_univ, true_and] at hw ⊢
        cases h : F x' w <;> simp [hw]
      have h2 := (card_le_card h1).trans (card_union_le _ _)
      have h3 := card_change hm
      rw [hF.zr, hF.zr, hz] at h3
      have := h c hc x' hz
      omega

set_option maxRecDepth 6000 in
/-- **Gadget B.** Two rounds after which the wires are split in `2 ^ β` equal parts, nearly in the right order. -/
theorem gadgetB (I : Type) [Fintype I] [DecidableEq I] (β K s : ℕ) (hβ : 50 ≤ β) (hK : (2 ^ β) ^ 150 ≤ K)
    (hI : 0 < Fintype.card I) (hs : 2 ^ β * s = Fintype.card I * 2 ^ K) :
    ∃ F : (I × V K → Bool) → I × V K → Bool, Net K 2 F ∧ ∃ part : I × V K → ℕ, (∀ w, part w < 2 ^ β) ∧
      (∀ a < 2 ^ β, #{w | part w = a} = s) ∧
      ∃ err, err * (2 ^ β) ^ 7 ≤ 3 * s ∧ ∀ c ≤ 2 ^ β, ∀ x,
        #{w | F x w = true ∧ part w < c} ≤ err + (c * s - zr x) ∧ #{w | F x w = false ∧ c ≤ part w} ≤ err + (zr x - c * s) := by
  classical
  set M := Fintype.card I with hM
  have hKβ : 150 * β ≤ K := by
    have h1 : 2 ^ (150 * β) ≤ K := by rwa [mul_comm, pow_mul]
    exact (Nat.lt_two_pow_self).le.trans h1
  have hK0 : 0 < K := by omega
  set B : ℝ := 2 ^ β with hB
  have hB1 : (1000 : ℝ) ≤ B := by
    calc (1000 : ℝ) ≤ 2 ^ 10 := by norm_num
      _ ≤ B := pow_le_pow_right₀ (by norm_num) (by omega)
  have hB0 : 0 < B := by linarith
  have hβB : (β : ℝ) ≤ B := by rw [hB]; exact_mod_cast (Nat.lt_two_pow_self (n := β)).le
  have hmid : K.choose (K / 2) * (2 ^ β) ^ 75 ≤ 2 ^ K := by
    refine (Nat.pow_le_pow_iff_left (n := 2) (by norm_num)).1 ?_
    calc (K.choose (K / 2) * (2 ^ β) ^ 75) ^ 2 = K.choose (K / 2) ^ 2 * (2 ^ β) ^ 150 := by ring
      _ ≤ K.choose (K / 2) ^ 2 * K := Nat.mul_le_mul_left _ hK
      _ ≤ 4 ^ K := middle_sq K
      _ = _ := by rw [← pow_mul, mul_comm K 2, pow_mul]; norm_num
  set n : ℝ := M * 2 ^ K with hn
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hI
  have hn1 : B ^ 150 ≤ n := by
    have h1 : (2 ^ β) ^ 150 ≤ 2 ^ K := hK.trans (Nat.lt_two_pow_self).le
    have h2 : B ^ 150 ≤ 2 ^ K := by rw [hB]; exact_mod_cast h1
    calc B ^ 150 ≤ 2 ^ K := h2
      _ ≤ n := by rw [hn]; exact le_mul_of_one_le_left (by positivity) hMR
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn1
  -- the rate
  have hz1 : (√3 / 2) ^ (48 * β) = ((3 / 4 : ℝ) ^ 24) ^ β := by
    have h2 : (√3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [← h2, ← pow_mul, ← pow_mul]
    congr 1; ring
  have hzlow : 1 / B ^ 10 ≤ (√3 / 2) ^ (48 * β) := by
    rw [hz1, hB, pow_right_comm (2 : ℝ) β 10, ← one_div_pow]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) β
  have hzup : (√3 / 2) ^ (48 * β) ≤ 1 / B ^ 8 := by
    rw [hz1, hB, pow_right_comm (2 : ℝ) β 8, ← one_div_pow]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) β
  have hmono : (#(monoc I K) : ℝ) ≤ Real.exp (n / B ^ 75 * (75 * B + 1)) := by
    have h1 : (#(monoc I K) : ℝ) ≤ ((∑ j ∈ range (M * K.choose (K / 2) + 1), (M * 2 ^ K).choose j : ℕ) : ℝ) := by
      exact_mod_cast card_monoc (I := I) K
    refine h1.trans ((sum_choose_le (M * 2 ^ K) (M * K.choose (K / 2)) (x := 1 / B ^ 75) (by positivity)
      (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by linarith))).trans ?_)
    have h2 : (1 / (1 / B ^ 75)) ≤ Real.exp (75 * B) := by
      rw [one_div_one_div, show (75 : ℝ) * B = ((75 : ℕ) : ℝ) * B by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ hB0.le (by have := Real.add_one_le_exp B; linarith) 75
    have h3 : ((M * K.choose (K / 2) : ℕ) : ℝ) ≤ n / B ^ 75 := by
      rw [le_div_iff₀ (by positivity), hn]
      have : M * K.choose (K / 2) * (2 ^ β) ^ 75 ≤ M * 2 ^ K := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hmid
      rw [hB]; exact_mod_cast this
    calc _ ≤ Real.exp (75 * B) ^ (M * K.choose (K / 2)) * Real.exp (((M * 2 ^ K : ℕ) : ℝ) * (1 / B ^ 75)) := by gcongr
      _ = Real.exp (((M * K.choose (K / 2) : ℕ) : ℝ) * (75 * B) + n / B ^ 75) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 2; rw [hn]; push_cast; ring
      _ ≤ _ := by
          refine Real.exp_le_exp.2 ?_
          have := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 75 * B by positivity)
          linarith
  have hsmall : (B + 1) * (n + 1) ≤ Real.exp (n / B ^ 60) := by
    have h1 : (n / B ^ 60) ^ 2 / 2 ≤ Real.exp (n / B ^ 60) := by
      have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ n / B ^ 60 by positivity)
      have h2 : 0 ≤ n / B ^ 60 := by positivity
      linarith
    refine le_trans ?_ h1
    have h3 : 1 ≤ n := le_trans (one_le_pow₀ (by linarith)) hn1
    have h4 : 8 * B * B ^ 120 ≤ n := by
      refine le_trans ?_ hn1
      calc 8 * B * B ^ 120 ≤ B * B * B ^ 120 := by gcongr; linarith
        _ = B ^ 122 * 1 := by ring
        _ ≤ B ^ 122 * B ^ 28 := by gcongr; exact one_le_pow₀ (by linarith)
        _ = _ := by ring
    calc (B + 1) * (n + 1) ≤ (2 * B) * (2 * n) := by gcongr <;> linarith
      _ = 8 * B * B ^ 120 * n / B ^ 120 / 2 := by field_simp; norm_num
      _ ≤ n * n / B ^ 120 / 2 := by gcongr
      _ = _ := by rw [div_pow, ← pow_mul]; ring
  have hnum : ((((2 ^ β : ℕ) : ℝ)) + 1) * #(monoc I K) * (M * 2 ^ K + 1) < 2 ^ ((√3 / 2) ^ (48 * β) * (M * 2 ^ (K - 48 * β) : ℝ)) := by
    have e0 : ((2 ^ β : ℕ) : ℝ) = B := by rw [hB]; push_cast; rfl
    rw [e0]
    have e1 : (M * 2 ^ (K - 48 * β) : ℝ) = n / B ^ 48 := by
      rw [hn, eq_div_iff (by positivity), hB, ← pow_mul, mul_assoc, ← pow_add]
      congr 2; omega
    have e2 : n / B ^ 58 ≤ (√3 / 2) ^ (48 * β) * (M * 2 ^ (K - 48 * β) : ℝ) := by
      rw [e1]
      calc n / B ^ 58 = 1 / B ^ 10 * (n / B ^ 48) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hzlow (by positivity)
    have e3 : Real.exp (n / B ^ 58 / 2) ≤ 2 ^ ((√3 / 2) ^ (48 * β) * (M * 2 ^ (K - 48 * β) : ℝ)) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      refine Real.exp_le_exp.2 ?_
      have := Real.log_two_gt_d9
      have h1 : 0 ≤ n / B ^ 58 := by positivity
      calc n / B ^ 58 / 2 = 1 / 2 * (n / B ^ 58) := by ring
        _ ≤ Real.log 2 * _ := mul_le_mul (by linarith) e2 h1 (by linarith)
    refine lt_of_lt_of_le ?_ e3
    calc (B + 1) * #(monoc I K) * (M * 2 ^ K + 1) = (B + 1) * (n + 1) * #(monoc I K) := by rw [hn]; ring
      _ ≤ Real.exp (n / B ^ 60) * Real.exp (n / B ^ 75 * (75 * B + 1)) := by gcongr
      _ = Real.exp (n / B ^ 60 + n / B ^ 75 * (75 * B + 1)) := (Real.exp_add _ _).symm
      _ < _ := by
          refine Real.exp_lt_exp.2 ?_
          have h1 : n / B ^ 60 = n / B ^ 58 * (1 / B ^ 2) := by field_simp
          have h2 : n / B ^ 75 * (75 * B + 1) = n / B ^ 58 * ((75 * B + 1) / B ^ 17) := by field_simp
          have h3 : 0 < n / B ^ 58 := by positivity
          have h4 : 1 / B ^ 2 ≤ 1 / 1000 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
          have h5 : (75 * B + 1) / B ^ 17 ≤ 76 / 1000 := by
            rw [div_le_iff₀ (by positivity)]
            have h6 : (1 : ℝ) ≤ B ^ 15 := one_le_pow₀ (by linarith)
            have h7 : B * 1000 * 1 ≤ B * B * B ^ 15 := by gcongr
            have h8 : B ^ 17 = B * B * B ^ 15 := by ring
            rw [h8]; linarith
          rw [h1, h2]
          nlinarith
  have hhK : 48 * β ≤ K := by omega
  have hL : 2 ^ β * 2 ^ (47 * β) = 2 ^ (48 * β) := by rw [← pow_add]; congr 1; omega
  obtain ⟨F, hF, part, hp1, hp2, h⟩ := split_exists I K (48 * β) (2 ^ β) (2 ^ (47 * β)) (by positivity) hL hhK hI hnum
  have hp3 : ∀ a < 2 ^ β, #{w | part w = a} = s := by
    intro a ha
    refine Nat.eq_of_mul_eq_mul_right (show 0 < 2 ^ β by positivity) ?_
    rw [hp2 a ha, ← hM, ← hs, mul_comm]
  have hcW : 2 ^ β * s = Fintype.card (I × V K) := by rw [hs]; simp [hM]
  refine ⟨F, hF, part, hp1, hp3, 3 * s / (2 ^ β) ^ 7, Nat.div_mul_le_self _ _, fun c hc x => ?_⟩
  refine split_all hF part (2 ^ β) s _ hcW hp3 (fun c hc x hx => ?_) c hc x
  have h1 := h c hc x (by rw [hx, ← hM, ← hs]; ring)
  rw [Nat.le_div_iff_mul_le (by positivity)]
  have h2 : (#{w | F x w = false ∧ c ≤ part w} : ℝ) ≤ 3 * (1 / B ^ 8) * n := by
    refine h1.trans ?_
    rw [← hM, ← hn]
    gcongr
  have h3 : n = B * s := by rw [hn, hB]; exact_mod_cast hs.symm
  have h4 : (#{w | F x w = false ∧ c ≤ part w} : ℝ) * B ^ 7 ≤ 3 * s := by
    calc _ ≤ 3 * (1 / B ^ 8) * (B * s) * B ^ 7 := by rw [← h3]; gcongr
      _ = 3 * s := by field_simp
  rw [hB] at h4
  exact_mod_cast h4

end ShuffleSort
