import conjectures.shuffle_sorting.GadgetA

/-! The numbers behind the two gadgets. -/

namespace ShuffleSort

open Finset

lemma sum_choose_le (n v : ℕ) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    ((∑ j ∈ range (v + 1), n.choose j : ℕ) : ℝ) ≤ (1 / x) ^ v * Real.exp (n * x) := by
  have h1 : ∑ j ∈ range (v + 1), x ^ j * (n.choose j : ℝ) ≤ (x + 1) ^ n := by
    rw [add_pow]
    simp only [one_pow, mul_one]
    calc _ ≤ ∑ j ∈ range (v + 1 + (n + 1)), x ^ j * (n.choose j : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun j _ _ => by positivity
      _ = _ := by
          symm
          refine sum_subset (range_mono (by omega)) fun j _ hj => ?_
          rw [mem_range, not_lt] at hj
          rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  have h2 : (x + 1) ^ n ≤ Real.exp (n * x) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) n
  have h3 : (1 : ℝ) ≤ 1 / x := by rw [le_div_iff₀ hx]; linarith
  push_cast
  calc ∑ j ∈ range (v + 1), (n.choose j : ℝ) ≤ ∑ j ∈ range (v + 1), (1 / x) ^ v * (x ^ j * n.choose j) := by
        refine sum_le_sum fun j hj => ?_
        rw [mem_range] at hj
        have h4 : (1 : ℝ) ≤ (1 / x) ^ v * x ^ j := by
          calc (1 : ℝ) = (1 / x) ^ j * x ^ j := by rw [← mul_pow, one_div_mul_cancel hx.ne', one_pow]
            _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h3 (by omega)) (by positivity)
        rw [← mul_assoc]
        exact le_mul_of_one_le_left (by positivity) h4
    _ = (1 / x) ^ v * ∑ j ∈ range (v + 1), x ^ j * (n.choose j : ℝ) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)

/-- One term of the union bound of gadget A. -/
lemma term_le {β g m b v : ℕ} (hβ : 10 ≤ β) (hg : g ≤ 9 * β) (hm : 0 < m) (hmb : m * 2 ^ β ≤ b) (hv : v * (2 ^ β) ^ 20 ≤ m) :
    ((∑ j ∈ range (v + 1), (b * 2 ^ g).choose j : ℕ) : ℝ) * (((b : ℝ) * 2 ^ g + 1) * Real.exp (3 * (m / b : ℝ) ^ 7 * m) *
      (m / b : ℝ) ^ ((1 / (2 ^ β) ^ 6 : ℝ) * m / 2)) ≤ ((b : ℝ) * 2 ^ g + 1) * Real.exp (-(m / (4 * (2 ^ β) ^ 6))) := by
  have hb : 0 < b := lt_of_lt_of_le (by positivity) hmb
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set B : ℝ := 2 ^ β with hB
  have hB1 : (1000 : ℝ) ≤ B := by
    calc (1000 : ℝ) ≤ 2 ^ 10 := by norm_num
      _ ≤ B := pow_le_pow_right₀ (by norm_num) hβ
  have hB0 : 0 < B := by linarith
  have hmb' : (m : ℝ) * B ≤ b := by rw [hB]; exact_mod_cast hmb
  have hv' : (v : ℝ) * B ^ 20 ≤ m := by rw [hB]; exact_mod_cast hv
  set y : ℝ := b / m with hy
  have hy0 : 0 < y := by positivity
  have hyB : B ≤ y := by rw [hy, le_div_iff₀ hmR]; linarith
  have hθ : (m / b : ℝ) = 1 / y := by rw [hy]; field_simp
  set L := Real.log y with hL
  have hyL : y = Real.exp L := (Real.exp_log hy0).symm
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hy0]
    have := Real.exp_one_lt_d9
    linarith
  -- the number of patterns
  set x : ℝ := 1 / (y * B ^ 20 * 2 ^ g) with hx
  have hx0 : 0 < x := by positivity
  have hg1 : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ (by norm_num)
  have hx1 : x ≤ 1 := by
    rw [hx, div_le_one (by positivity)]
    have : (1 : ℝ) ≤ B ^ 20 := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) ≤ y := by linarith
    calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ _ := by gcongr
  have h1 := sum_choose_le (b * 2 ^ g) v hx0 hx1
  have h2 : (1 / x) ≤ Real.exp (30 * L) := by
    have e1 : (1 / x) = y * B ^ 20 * 2 ^ g := by rw [hx, one_div_one_div]
    have e2 : (2 : ℝ) ^ g ≤ B ^ 9 := by
      rw [hB, ← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    rw [e1, show (30 : ℝ) * L = ((30 : ℕ) : ℝ) * L by norm_num, Real.exp_nat_mul, ← hyL]
    calc y * B ^ 20 * 2 ^ g ≤ y * y ^ 20 * y ^ 9 := by gcongr; exact e2.trans (by gcongr)
      _ = y ^ 30 := by ring
  have h3 : (1 / x) ^ v ≤ Real.exp (v * (30 * L)) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) h2 v
  have h4 : ((b * 2 ^ g : ℕ) : ℝ) * x = m / B ^ 20 := by
    rw [hx, hy]; push_cast; field_simp
  rw [h4] at h1
  have h5 : (m / b : ℝ) ^ ((1 / B ^ 6 : ℝ) * m / 2) = Real.exp (-L * ((1 / B ^ 6 : ℝ) * m / 2)) := by
    rw [Real.rpow_def_of_pos (by positivity), hθ, one_div, Real.log_inv]
  have h6 : 3 * (m / b : ℝ) ^ 7 * m ≤ 3 * (1 / B) ^ 7 * m := by
    have : (m / b : ℝ) ≤ 1 / B := by rw [hθ]; exact one_div_le_one_div_of_le hB0 hyB
    gcongr
  have hbg : (0 : ℝ) < b * 2 ^ g + 1 := by positivity
  calc _ ≤ (Real.exp (v * (30 * L)) * Real.exp (m / B ^ 20)) * (((b : ℝ) * 2 ^ g + 1) * Real.exp (3 * (1 / B) ^ 7 * m) *
      Real.exp (-L * ((1 / B ^ 6 : ℝ) * m / 2))) := by
        rw [h5]
        have h7 := h1.trans (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le)
        have h8 := Real.exp_le_exp.2 h6
        gcongr
    _ = ((b : ℝ) * 2 ^ g + 1) * Real.exp (v * (30 * L) + m / B ^ 20 + 3 * (1 / B) ^ 7 * m + -L * ((1 / B ^ 6 : ℝ) * m / 2)) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hbg.le
        set u : ℝ := 1 / B with hu
        have hu0 : 0 < u := by positivity
        have hu1 : u ≤ 1 / 1000 := one_div_le_one_div_of_le (by norm_num) hB1
        have e1 : (m : ℝ) / B ^ 20 = m * u ^ 6 * u ^ 14 := by rw [hu]; field_simp
        have e2 : (1 / B ^ 6 : ℝ) = u ^ 6 := by rw [hu]; field_simp
        have e3 : (m : ℝ) / (4 * B ^ 6) = m * u ^ 6 / 4 := by rw [hu]; field_simp
        have e4 : (v : ℝ) ≤ m * u ^ 6 * u ^ 14 := by rw [← e1, le_div_iff₀ (by positivity)]; exact hv'
        have e5 : u ^ 14 ≤ 1 / 1000 := by
          calc u ^ 14 = u * u ^ 13 := by ring
            _ ≤ 1 / 1000 * 1 := by gcongr; exact pow_le_one₀ hu0.le (by linarith)
            _ = _ := by norm_num
        rw [e1, e2, e3]
        set A := (m : ℝ) * u ^ 6 with hA
        have hA0 : 0 < A := by positivity
        have e6 : (v : ℝ) * (30 * L) ≤ A * (1 / 1000) * (30 * L) := by
          refine mul_le_mul_of_nonneg_right (e4.trans ?_) (by linarith)
          exact mul_le_mul_of_nonneg_left e5 hA0.le
        have e7 : A * u ^ 14 ≤ A * (1 / 1000) := mul_le_mul_of_nonneg_left e5 hA0.le
        have e8 : 3 * u ^ 7 * m = A * (3 * u) := by rw [hA]; ring
        have e9 : A * (3 * u) ≤ A * (3 / 1000) := mul_le_mul_of_nonneg_left (by linarith) hA0.le
        have e10 : -L * (u ^ 6 * m / 2) = -(A * L) / 2 := by rw [hA]; ring
        have e11 : A ≤ A * L := le_mul_of_one_le_right hA0.le hL1
        rw [e8, e10]
        nlinarith

/-- The number of words of weight less than `w`. -/
lemma card_wt_lt (K w : ℕ) : #{v : V K | wt v < w} = ∑ j ∈ range w, K.choose j := by
  have h1 : ∀ j, #{v : V K | wt v = j} = K.choose j := by
    intro j
    have h2 : #{v : V K | wt v = j} = #(powersetCard j (univ : Finset (Fin K))) := by
      refine card_bij (fun v _ => supp v) (fun v hv => ?_) (fun u _ v _ h => supp_inj h) (fun s hs => ?_)
      · rw [mem_powersetCard]; exact ⟨subset_univ _, (supp_card v).trans (by simpa using hv)⟩
      · refine ⟨fun i => decide (i ∈ s), ?_, supp_surj s⟩
        simp only [mem_filter, mem_univ, true_and]
        rw [← supp_card, supp_surj]
        exact (mem_powersetCard.1 hs).2
    rw [h2, card_powersetCard, card_univ, Fintype.card_fin]
  rw [card_eq_sum_card_fiberwise (f := fun v : V K => wt v) (t := range w) (fun v hv => by simpa using hv)]
  refine sum_congr rfl fun j hj => ?_
  rw [← h1 j, filter_filter]
  congr 1; ext v
  simp only [mem_filter, mem_univ, true_and]
  rw [mem_range] at hj
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨by omega, h⟩

lemma sum_choose_pow (K w : ℕ) : ∑ j ∈ range w, K.choose j ≤ (K + 1) ^ w := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [sum_range_succ]
    have h1 : K.choose w ≤ K ^ w := Nat.choose_le_pow K w
    have h2 : K ^ w ≤ (K + 1) ^ w := Nat.pow_le_pow_left (by omega) w
    rw [pow_succ, mul_add, mul_one]
    rcases Nat.eq_zero_or_pos K with h | h
    · subst h; rcases w with _ | w
      · simp
      · simp at ih ⊢; exact ih
    · have : (K + 1) ^ w ≤ (K + 1) ^ w * K := Nat.le_mul_of_pos_right _ h
      omega

lemma card_nearEnds (g : ℕ) : #(nearEnds g) ≤ 2 * (g + 1) ^ 4 := by
  unfold nearEnds
  rw [filter_or]
  refine (card_union_le _ _).trans ?_
  have h1 : #{v : V g | wt v < 4} ≤ (g + 1) ^ 4 := by rw [card_wt_lt]; exact sum_choose_pow g 4
  have h2 : #{v : V g | wt (neg v) < 4} = #{v : V g | wt v < 4} := card_equiv negE_aux.toPerm fun v => by simp [Function.Involutive.toPerm]
  omega

/-- The first weight that is kept. -/
lemma exists_w1 (K ρ L : ℕ) (hL : L ≤ K) (h : (K + 1) ^ L ≤ 2 ^ (K - ρ)) :
    ∃ w1 ≤ K, L ≤ w1 ∧ #{v : V K | wt v < w1} ≤ 2 ^ (K - ρ) ∧ 2 ^ (K - ρ) ≤ ∑ w ∈ range (w1 + 1), K.choose w := by
  classical
  let P : ℕ → Prop := fun w => #{v : V K | wt v < w} ≤ 2 ^ (K - ρ)
  have hPL : P L := by
    change #{v : V K | wt v < L} ≤ _
    rw [card_wt_lt]; exact (sum_choose_pow K L).trans h
  refine ⟨Nat.findGreatest P K, Nat.findGreatest_le K, Nat.le_findGreatest hL hPL, Nat.findGreatest_spec hL hPL, ?_⟩
  by_cases hw : Nat.findGreatest P K = K
  · rw [hw, Nat.sum_range_choose]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · have h1 : ¬ P (Nat.findGreatest P K + 1) :=
      Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (Nat.lt_of_le_of_ne (Nat.findGreatest_le K) hw)
    change ¬ #{v : V K | wt v < _} ≤ _ at h1
    rw [card_wt_lt] at h1
    omega

lemma pow_bound (t : ℕ) (ht : 50 ≤ t) : (9 * t + 1) ^ 4 ≤ 2 ^ (t - 3) := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : 2 ^ (n + 1 - 3) = 2 * 2 ^ (n - 3) := by rw [← pow_succ']; congr 1; omega
    rw [h1]
    refine le_trans ?_ (Nat.mul_le_mul_left 2 ih)
    have h2 : 10 * (9 * (n + 1) + 1) ≤ 11 * (9 * n + 1) := by omega
    have h3 := Nat.pow_le_pow_left h2 4
    rw [mul_pow, mul_pow] at h3
    norm_num at h3
    omega

lemma sq_bound (t : ℕ) (ht : 7500 ≤ t) : 3 * (t + 1) * (t + 1) + 10 * t ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base =>
    calc 3 * (7500 + 1) * (7500 + 1) + 10 * 7500 ≤ 2 ^ 100 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  | succ n hn ih => rw [pow_succ]; nlinarith

/-- **Gadget A.** Two rounds after which the few zeros (or ones) are nearly all at chosen places. -/
theorem gadgetA (I : Type) [Fintype I] [DecidableEq I] (β K E : ℕ) (hβ : 50 ≤ β) (hK : (2 ^ β) ^ 150 ≤ K)
    (hM : Fintype.card I * 2 ^ K ≤ 2 ^ (1000 * K)) (hE1 : 2 * E ≤ Fintype.card I) (hE0 : 0 < E) (hE2 : Fintype.card I ≤ (2 ^ β) ^ 8 * E) :
    ∃ F : (I × V K → Bool) → I × V K → Bool, Net K 2 F ∧ ∃ up : Finset (I × V K), #up = 2 * E * 2 ^ K ∧
      ∀ x, (zr x * (2 ^ β) ^ 2 ≤ E * 2 ^ K → #{w | F x w = false ∧ w ∉ up} * (2 ^ β) ^ 6 ≤ zr x) ∧
        (on x * (2 ^ β) ^ 2 ≤ E * 2 ^ K → #{w | F x w = true ∧ w ∉ up} * (2 ^ β) ^ 6 ≤ on x) := by
  classical
  set M := Fintype.card I with hMdef
  have hM0 : 0 < M := by omega
  -- the exponent of the ends
  have hex : ∃ ρ, 2 * M ≤ E * 2 ^ ρ := ⟨2 * M, le_trans (Nat.lt_two_pow_self).le (Nat.le_mul_of_pos_left _ hE0)⟩
  obtain ⟨ρ, hρ1, hρ2⟩ : ∃ ρ, 2 * M ≤ E * 2 ^ ρ ∧ E * 2 ^ ρ < 4 * M := by
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    rcases h : Nat.find hex with _ | r
    · rw [pow_zero]; omega
    · have := Nat.find_min hex (m := r) (by omega)
      rw [pow_succ, ← mul_assoc]; omega
  have hρ3 : 2 ≤ ρ := by
    by_contra hcon
    have : 2 ^ ρ ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := Nat.mul_le_mul_left E this
    omega
  have hρ4 : ρ < 8 * β + 2 := by
    have h1 : E * 2 ^ ρ < E * 2 ^ (8 * β + 2) := by
      calc _ < 4 * M := hρ2
        _ ≤ 4 * ((2 ^ β) ^ 8 * E) := by omega
        _ = _ := by rw [pow_add, pow_mul']; ring
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 (Nat.lt_of_mul_lt_mul_left h1)
  set g := ρ + β - 3 with hg
  have hKβ : 150 * β ≤ Nat.log 2 K := by
    refine Nat.le_log_of_pow_le (by norm_num) ?_
    rwa [mul_comm, pow_mul]
  set t := Nat.log 2 K with ht
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hK
  have ht1 : 2 ^ t ≤ K := Nat.pow_log_le_self 2 hK0.ne'
  have ht2 : K < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by norm_num) K
  have hsq := sq_bound t (by omega)
  -- the first weight
  obtain ⟨w1, hw1, hLw, hlow, hhigh⟩ := exists_w1 K ρ (3 * (t + 1)) (by nlinarith) (by
    calc (K + 1) ^ (3 * (t + 1)) ≤ (2 ^ (t + 1)) ^ (3 * (t + 1)) := Nat.pow_le_pow_left ht2 _
      _ = 2 ^ ((t + 1) * (3 * (t + 1))) := by rw [← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by
          have : (t + 1) * (3 * (t + 1)) = 3 * (t + 1) * (t + 1) := by ring
          omega))
  have hw2 : K ^ 3 ≤ 2 ^ w1 := by
    calc K ^ 3 ≤ (2 ^ (t + 1)) ^ 3 := Nat.pow_le_pow_left ht2.le 3
      _ = 2 ^ (3 * (t + 1)) := by rw [← pow_mul, mul_comm]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hLw
  have hρK : ρ + g ≤ K := by omega
  have h2ρ : 4 ≤ 2 ^ ρ := by calc 4 = 2 ^ 2 := rfl
                              _ ≤ 2 ^ ρ := Nat.pow_le_pow_right (by norm_num) hρ3
  -- the middle binomial coefficient
  have hmid : K.choose (K / 2) * (2 ^ β) ^ 75 ≤ 2 ^ K := by
    refine (Nat.pow_le_pow_iff_left (n := 2) (by norm_num)).1 ?_
    calc (K.choose (K / 2) * (2 ^ β) ^ 75) ^ 2 = K.choose (K / 2) ^ 2 * (2 ^ β) ^ 150 := by ring
      _ ≤ K.choose (K / 2) ^ 2 * K := Nat.mul_le_mul_left _ hK
      _ ≤ 4 ^ K := middle_sq K
      _ = _ := by rw [← pow_mul, mul_comm K 2, pow_mul]; norm_num
  have hKρ : 2 ^ (K - ρ) * 2 ^ ρ = 2 ^ K := by rw [← pow_add]; congr 1; omega
  have hmid2 : K.choose (K / 2) * (2 ^ β) ^ 20 ≤ 2 ^ (K - ρ) := by
    refine Nat.le_of_mul_le_mul_right ?_ (show 0 < 2 ^ ρ by positivity)
    rw [hKρ]
    refine le_trans ?_ hmid
    rw [mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    rw [← pow_mul, ← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  set b := M * (2 ^ (K - ρ - g) * (2 ^ ρ - 2)) with hb
  have hsplit : 2 ^ (K - ρ - g) * 2 ^ g = 2 ^ (K - ρ) := by rw [← pow_add]; congr 1; omega
  have hbig : M * 2 ^ (K - ρ - g) * 2 ^ ρ ≤ 2 * b := by
    rw [hb]
    calc M * 2 ^ (K - ρ - g) * 2 ^ ρ ≤ M * 2 ^ (K - ρ - g) * (2 * (2 ^ ρ - 2)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hb0 : 0 < b := by
    have : 0 < M * 2 ^ (K - ρ - g) * 2 ^ ρ := by positivity
    omega
  have hbn : b * 2 ^ g ≤ M * 2 ^ K := by
    calc b * 2 ^ g = M * ((2 ^ (K - ρ - g) * 2 ^ g) * (2 ^ ρ - 2)) := by rw [hb]; ring
      _ ≤ M * (2 ^ (K - ρ) * 2 ^ ρ) := by rw [hsplit]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by rw [hKρ]
  set mmax := E * 2 ^ K / (2 ^ β) ^ 2 with hmm
  have hmaxB : mmax * 2 ^ β ≤ b := by
    have h1 : mmax * (2 ^ β) ^ 2 ≤ E * 2 ^ K := Nat.div_mul_le_self _ _
    have h2 : E * 2 ^ K * 8 = (E * 2 ^ ρ) * (2 ^ (K - ρ - g) * 2 ^ ρ) * 2 ^ β := by
      have h3 : 2 ^ g * 8 = 2 ^ ρ * 2 ^ β := by
        rw [← pow_add, show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]; congr 1; omega
      rw [← hKρ, ← hsplit]
      calc E * (2 ^ (K - ρ - g) * 2 ^ g * 2 ^ ρ) * 8 = E * 2 ^ (K - ρ - g) * 2 ^ ρ * (2 ^ g * 8) := by ring
        _ = _ := by rw [h3]; ring
    have h4 : (mmax * 2 ^ β) * (8 * 2 ^ β) ≤ b * (8 * 2 ^ β) := by
      calc (mmax * 2 ^ β) * (8 * 2 ^ β) = mmax * (2 ^ β) ^ 2 * 8 := by ring
        _ ≤ E * 2 ^ K * 8 := Nat.mul_le_mul_right _ h1
        _ = (E * 2 ^ ρ) * (2 ^ (K - ρ - g) * 2 ^ ρ) * 2 ^ β := h2
        _ ≤ (4 * M) * (2 ^ (K - ρ - g) * 2 ^ ρ) * 2 ^ β := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hρ2.le)
        _ = 4 * (M * 2 ^ (K - ρ - g) * 2 ^ ρ) * 2 ^ β := by ring
        _ ≤ 4 * (2 * b) * 2 ^ β := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hbig)
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right h4 (by positivity)
  have h2β : 1 ≤ 2 ^ β := Nat.one_le_two_pow
  -- the union bound
  have hnum : ∑ m ∈ Icc (2 ^ w1) mmax, ((∑ j ∈ range (m / (2 ^ β) ^ 20 + 1), (b * 2 ^ g).choose j : ℕ) : ℝ) *
      (((b : ℝ) * 2 ^ g + 1) * Real.exp (3 * (m / b : ℝ) ^ 7 * m) * (m / b : ℝ) ^ ((1 / (2 ^ β) ^ 6 : ℝ) * m / 2)) < 1 / 2 := by
    have h1 : ∀ m ∈ Icc (2 ^ w1) mmax, ((∑ j ∈ range (m / (2 ^ β) ^ 20 + 1), (b * 2 ^ g).choose j : ℕ) : ℝ) *
      (((b : ℝ) * 2 ^ g + 1) * Real.exp (3 * (m / b : ℝ) ^ 7 * m) * (m / b : ℝ) ^ ((1 / (2 ^ β) ^ 6 : ℝ) * m / 2)) ≤
        ((b : ℝ) * 2 ^ g + 1) * Real.exp (-(2003 * K)) := by
      intro m hm
      rw [mem_Icc] at hm
      refine (term_le (by omega) (by omega) (lt_of_lt_of_le (by positivity) hm.1) ((Nat.mul_le_mul_right _ hm.2).trans hmaxB)
        (Nat.div_mul_le_self _ _)).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
      rw [le_div_iff₀ (by positivity)]
      have h2 : 2003 * K * (4 * (2 ^ β) ^ 6) ≤ m := by
        refine le_trans ?_ (hw2.trans hm.1)
        have h3 : 8012 * (2 ^ β) ^ 6 ≤ K := by
          refine le_trans ?_ hK
          have h4 : 8012 ≤ (2 ^ β) ^ 1 := by
            rw [pow_one]
            calc 8012 ≤ 2 ^ 50 := by norm_num
              _ ≤ 2 ^ β := Nat.pow_le_pow_right (by norm_num) hβ
          calc 8012 * (2 ^ β) ^ 6 ≤ (2 ^ β) ^ 1 * (2 ^ β) ^ 6 := Nat.mul_le_mul_right _ h4
            _ = (2 ^ β) ^ 7 := by ring
            _ ≤ _ := Nat.pow_le_pow_right h2β (by norm_num)
        calc 2003 * K * (4 * (2 ^ β) ^ 6) = K * (8012 * (2 ^ β) ^ 6) := by ring
          _ ≤ K * K := Nat.mul_le_mul_left _ h3
          _ ≤ K * K * K := Nat.le_mul_of_pos_right _ hK0
          _ = K ^ 3 := by ring
      exact_mod_cast h2
    refine lt_of_le_of_lt (sum_le_card_nsmul _ _ _ h1) ?_
    rw [nsmul_eq_mul]
    have hn : b * 2 ^ g ≤ 2 ^ (1000 * K) := hbn.trans hM
    have hcard : #(Icc (2 ^ w1) mmax) ≤ 2 ^ (1000 * K) := by
      rw [Nat.card_Icc]
      have h2 : mmax ≤ b := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hmaxB
      have h3 : b ≤ b * 2 ^ g := Nat.le_mul_of_pos_right _ (by positivity)
      have h4 : 1 ≤ 2 ^ w1 := Nat.one_le_two_pow
      omega
    have h5 : ((b : ℝ) * 2 ^ g + 1) ≤ 2 * 2 ^ (1000 * K) := by
      have h6 : (b : ℝ) * 2 ^ g ≤ 2 ^ (1000 * K) := by exact_mod_cast hn
      have h7 : (1 : ℝ) ≤ 2 ^ (1000 * K) := one_le_pow₀ (by norm_num)
      linarith
    have h8 : (#(Icc (2 ^ w1) mmax) : ℝ) ≤ 2 ^ (1000 * K) := by exact_mod_cast hcard
    have h9 : (2 : ℝ) ^ (2003 * K) ≤ Real.exp (2003 * K) := by
      have : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
      calc (2 : ℝ) ^ (2003 * K) ≤ Real.exp 1 ^ (2003 * K) := pow_le_pow_left₀ (by norm_num) this _
        _ = _ := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
    calc _ ≤ (2 : ℝ) ^ (1000 * K) * (2 * 2 ^ (1000 * K) * Real.exp (-(2003 * K))) := by gcongr
      _ = 2 ^ (2000 * K + 1) / Real.exp (2003 * K) := by
          rw [Real.exp_neg, pow_succ, show 2000 * K = 1000 * K + 1000 * K by ring, pow_add]; field_simp
      _ ≤ 2 ^ (2000 * K + 1) / 2 ^ (2003 * K) := div_le_div_of_nonneg_left (by positivity) (by positivity) h9
      _ < 1 / 2 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num), one_mul, ← pow_succ]
          exact pow_lt_pow_right₀ (by norm_num) (by omega)
  have hcardE : #(nearEnds g) * 2 ^ ρ ≤ 2 * 2 ^ g := by
    have h1 : (g + 1) ^ 4 ≤ 2 ^ (β - 3) := (Nat.pow_le_pow_left (by omega) 4).trans (pow_bound β hβ)
    calc #(nearEnds g) * 2 ^ ρ ≤ 2 * 2 ^ (β - 3) * 2 ^ ρ := Nat.mul_le_mul_right _ ((card_nearEnds g).trans (Nat.mul_le_mul_left _ h1))
      _ = 2 * 2 ^ g := by rw [mul_assoc, ← pow_add]; congr 2; omega
  obtain ⟨F, hF, up, hup, h⟩ := ends_exists I K ρ g w1 mmax (2 * E * 2 ^ K) (fun m => m / (2 ^ β) ^ 20) (1 / (2 ^ β) ^ 6) (by positivity)
    (by omega) hρK hw1 hlow (fun m s hs => by
      rw [Nat.le_div_iff_mul_le (by positivity)]
      refine Nat.le_of_mul_le_mul_right ?_ (Nat.choose_pos (Nat.div_le_self K 2) : 0 < K.choose (K / 2))
      calc s * (2 ^ β) ^ 20 * K.choose (K / 2) = s * (K.choose (K / 2) * (2 ^ β) ^ 20) := by ring
        _ ≤ s * 2 ^ (K - ρ) := Nat.mul_le_mul_left _ hmid2
        _ ≤ s * ∑ w ∈ range (w1 + 1), K.choose w := Nat.mul_le_mul_left _ hhigh
        _ ≤ _ := hs) hb0 ((Nat.le_mul_of_pos_right _ (by positivity)).trans hmaxB) (by
      rw [← hMdef, ← hb]
      refine Nat.le_of_mul_le_mul_right ?_ (show 0 < 2 ^ ρ by positivity)
      calc (M * (2 * 2 ^ (K - ρ)) + b * #(nearEnds g)) * 2 ^ ρ = 2 * M * (2 ^ (K - ρ) * 2 ^ ρ) + b * (#(nearEnds g) * 2 ^ ρ) := by ring
        _ ≤ 2 * M * 2 ^ K + b * (2 * 2 ^ g) := by rw [hKρ]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hcardE) _
        _ = 2 * M * 2 ^ K + 2 * (b * 2 ^ g) := by ring
        _ ≤ 2 * M * 2 ^ K + 2 * (M * 2 ^ K) := by omega
        _ = 2 * (2 * M) * 2 ^ K := by ring
        _ ≤ 2 * (E * 2 ^ ρ) * 2 ^ K := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hρ1)
        _ = _ := by ring) (Nat.mul_le_mul_right _ hE1) hnum
  refine ⟨F, hF, up, hup, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have h1 := (h x).1 ((Nat.le_div_iff_mul_le (by positivity)).2 hx)
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h1
    exact_mod_cast h1
  · have h1 := (h x).2 ((Nat.le_div_iff_mul_le (by positivity)).2 hx)
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h1
    exact_mod_cast h1

end ShuffleSort
