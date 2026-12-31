import conjectures.shuffle_sorting.Bag

/-! The tree of bags: strangers, and the balance of a critical bag. -/

namespace ShuffleSort

open Finset

variable {W : Type} [Fintype W]

/-- At time `t` the wires are in bags `(level, index)`; the bags of a level have the same size. -/
structure Geo (B N t : ℕ) (lev idx : W → ℕ) (size : ℕ → ℕ) : Prop where
  idx_lt : ∀ w, idx w < B ^ lev w
  card : ∀ i a, a < B ^ i → #{w | lev w = i ∧ idx w = a} = size i
  size_le : ∀ i, size i * B ^ t ≤ N * B ^ (5 * i)
  odd : ∀ i, (t + i) % 2 = 1 → size i = 0
  lev_le : ∀ w, lev w ≤ t

/-- Few ones in bags whose `k`-th ancestor lies left of the border. -/
def SL (B N t : ℕ) (F : (W → Bool) → W → Bool) (lev idx : W → ℕ) : Prop :=
  ∀ x i k, k ≤ i → #{w | lev w = i ∧ F x w = true ∧ (idx w / B ^ k + 1) * B ^ k * N ≤ zr x * B ^ i} * B ^ (t + 10 + 9 * k) ≤ N * B ^ (5 * i)

/-- Few zeros in bags whose `k`-th ancestor lies right of the border. -/
def SR (B N t : ℕ) (F : (W → Bool) → W → Bool) (lev idx : W → ℕ) : Prop :=
  ∀ x i k, k ≤ i → #{w | lev w = i ∧ F x w = false ∧ zr x * B ^ i ≤ idx w / B ^ k * B ^ k * N} * B ^ (t + 10 + 9 * k) ≤ N * B ^ (5 * i)

lemma sum_half_left (c : ℕ) : ∑ l ∈ range c, (1 / 2 : ℝ) ^ (c - l) ≤ 1 := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [sum_range_succ]
    have : ∑ l ∈ range c, (1 / 2 : ℝ) ^ (c + 1 - l) = (1 / 2) * ∑ l ∈ range c, (1 / 2 : ℝ) ^ (c - l) := by
      rw [mul_sum]
      refine sum_congr rfl fun l hl => ?_
      rw [mem_range] at hl
      rw [show c + 1 - l = (c - l) + 1 by omega, pow_succ]; ring
    rw [this, show c + 1 - c = 1 by omega]
    linarith

lemma sum_half (c L : ℕ) (hc : c ≤ L) : ∑ l ∈ range L, (1 / 2 : ℝ) ^ (l - c + (c - l)) ≤ 3 := by
  rw [← sum_range_add_sum_Ico _ hc]
  have h1 : ∑ l ∈ range c, (1 / 2 : ℝ) ^ (l - c + (c - l)) ≤ 1 := by
    refine le_trans (le_of_eq (sum_congr rfl fun l hl => ?_)) (sum_half_left c)
    rw [mem_range] at hl
    congr 1; omega
  have h2 : ∑ l ∈ Ico c L, (1 / 2 : ℝ) ^ (l - c + (c - l)) ≤ 2 := by
    rw [sum_Ico_eq_sum_range]
    refine le_trans (le_of_eq (sum_congr rfl fun l _ => ?_)) (sum_geometric_two_le (L - c))
    congr 1; omega
  linarith

section
variable {B N t : ℕ} {lev idx : W → ℕ} {size : ℕ → ℕ}

lemma Geo.card_lt (h : Geo B N t lev idx size) (hB : 0 < B) (l m : ℕ) : #{w | lev w = l ∧ idx w < m} ≤ m * size l := by
  classical
  rw [card_eq_sum_card_fiberwise (f := idx) (t := range m) (fun w hw => by simp at hw ⊢; exact hw.2)]
  refine (sum_le_card_nsmul _ _ (size l) fun a _ => ?_).trans (by simp)
  by_cases ha : a < B ^ l
  · rw [← h.card l a ha, filter_filter]
    refine card_le_card fun w hw => ?_
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    exact ⟨hw.1.1, hw.2⟩
  · rw [filter_filter]
    have : #{w | (lev w = l ∧ idx w < m) ∧ idx w = a} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      rintro w - ⟨⟨h1, _⟩, h2⟩
      have := h.idx_lt w
      rw [h1, h2] at this
      exact ha this
    omega

lemma Geo.card_level (h : Geo B N t lev idx size) (l : ℕ) : #{w | lev w = l} = B ^ l * size l := by
  classical
  rw [card_eq_sum_card_fiberwise (f := idx) (t := range (B ^ l)) (fun w hw => by
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hw
    have := h.idx_lt w; rw [hw] at this; simpa using this)]
  rw [sum_congr rfl (g := fun _ => size l)]
  · simp
  · intro a ha
    rw [mem_range] at ha
    rw [← h.card l a ha, filter_filter]

lemma Geo.sum_size (h : Geo B N t lev idx size) (hN : Fintype.card W = N) : ∑ l ∈ range (t + 1), B ^ l * size l = N := by
  classical
  rw [← hN, ← card_univ, card_eq_sum_card_fiberwise (f := lev) (t := range (t + 1)) (fun w _ => by
    have := h.lev_le w; simp; omega)]
  exact sum_congr rfl fun l _ => (h.card_level l).symm

/-- The zeros on one level. -/
lemma level_bound (h : Geo B N t lev idx size) (hB : 0 < B) {F : (W → Bool) → W → Bool} (hR : SR B N t F lev idx) (x : W → Bool) (l m m' k : ℕ)
    (hk : k ≤ l) (hm' : ∀ a, m' ≤ a → zr x * B ^ l ≤ a / B ^ k * B ^ k * N) :
    (#{w | lev w = l ∧ F x w = false} : ℝ) ≤ m * size l + #{w | lev w = l ∧ F x w = false ∧ m ≤ idx w ∧ idx w < m'} +
      (N * B ^ (5 * l) : ℝ) / B ^ (t + 10 + 9 * k) := by
  classical
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have h1 : ({w | lev w = l ∧ F x w = false} : Finset W) ⊆ (({w | lev w = l ∧ idx w < m} : Finset W) ∪
      ({w | lev w = l ∧ F x w = false ∧ m ≤ idx w ∧ idx w < m'} : Finset W)) ∪
      ({w | lev w = l ∧ F x w = false ∧ zr x * B ^ l ≤ idx w / B ^ k * B ^ k * N} : Finset W) := by
    intro w hw
    simp only [mem_union, mem_filter, mem_univ, true_and] at hw ⊢
    by_cases h1 : idx w < m
    · exact Or.inl (Or.inl ⟨hw.1, h1⟩)
    · by_cases h2 : idx w < m'
      · exact Or.inl (Or.inr ⟨hw.1, hw.2, by omega, h2⟩)
      · exact Or.inr ⟨hw.1, hw.2, hm' _ (by omega)⟩
  have h2 := (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have h3 := h.card_lt hB l m
  have h4 := hR x l k hk
  have h5 : (#{w | lev w = l ∧ F x w = false ∧ zr x * B ^ l ≤ idx w / B ^ k * B ^ k * N} : ℝ) ≤ (N * B ^ (5 * l) : ℝ) / B ^ (t + 10 + 9 * k) := by
    rw [le_div_iff₀ (by positivity)]; exact_mod_cast h4
  have h6 : (#{w | lev w = l ∧ F x w = false} : ℝ) ≤ m * size l + #{w | lev w = l ∧ F x w = false ∧ m ≤ idx w ∧ idx w < m'} +
      #{w | lev w = l ∧ F x w = false ∧ zr x * B ^ l ≤ idx w / B ^ k * B ^ k * N} := by
    exact_mod_cast h2.trans (by omega)
  linarith

/-- **Balance.** When the border lies between two children of the bag `(j, a)`, the bag has about its share of zeros. -/
lemma balance (h : Geo B N t lev idx size) (hB : 1000 ≤ B) (hN : Fintype.card W = N) (hN0 : 0 < N) {F : (W → Bool) → W → Bool}
    (hz : ∀ x, zr (F x) = zr x) (hR : SR B N t F lev idx) (x : W → Bool) (j a c : ℕ) (hj : (t + j) % 2 = 0) (hjt : j ≤ t) (hc : c ≤ B)
    (hx : zr x * B ^ (j + 1) = (a * B + c) * N) :
    (c : ℝ) / B * size j ≤ #{w | lev w = j ∧ F x w = false ∧ idx w = a} + 12 * (N * B ^ (5 * j) : ℝ) / B ^ (t + 9) := by
  classical
  have hB0 : 0 < B := by omega
  have hBR : (1000 : ℝ) ≤ B := by exact_mod_cast hB
  have hBpos : (0 : ℝ) < B := by linarith
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN0
  set ρ := zr x with hρ
  set D : ℝ := 4 * (N * B ^ (5 * j) : ℝ) / B ^ (t + 9) with hD
  have hD0 : 0 < D := by positivity
  let Z : ℕ → ℝ := fun l => #{w | lev w = l ∧ F x w = false}
  let sh : ℕ → ℝ := fun l => B ^ l * size l * ρ / N
  let cor : ℕ → ℝ := fun l => if l = j then (#{w | lev w = j ∧ F x w = false ∧ idx w = a} : ℝ) - c / B * size j else 0
  have hxR : (ρ : ℝ) * B ^ (j + 1) = (a * B + c) * N := by exact_mod_cast hx
  have hsZ : ∑ l ∈ range (t + 1), Z l = ρ := by
    have : ∑ l ∈ range (t + 1), #{w | lev w = l ∧ F x w = false} = ρ := by
      rw [hρ, ← hz x]; unfold zr
      rw [card_eq_sum_card_fiberwise (f := lev) (t := range (t + 1)) (fun w _ => by have := h.lev_le w; simp; omega)]
      refine sum_congr rfl fun l _ => ?_
      rw [filter_filter]; congr 1; ext w; simp [and_comm]
    simp only [Z]; exact_mod_cast this
  have hssh : ∑ l ∈ range (t + 1), sh l = ρ := by
    simp only [sh]
    rw [← sum_div, ← sum_mul]
    have : (∑ l ∈ range (t + 1), (B : ℝ) ^ l * size l) = N := by exact_mod_cast h.sum_size hN
    rw [this]; field_simp
  -- one level
  have hone : ∀ l ∈ range (t + 1), Z l ≤ sh l + cor l + D * (1 / 2) ^ (l - j + (j - l)) := by
    intro l _
    have hDl : 0 ≤ D * (1 / 2) ^ (l - j + (j - l)) := by positivity
    by_cases hpar : (t + l) % 2 = 1
    · have h1 : Z l = 0 := by
        have h2 := h.card_level l
        rw [h.odd l hpar, mul_zero, card_eq_zero, filter_eq_empty_iff] at h2
        simp only [Z, Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
        intro w hw h3; exact h2 hw h3.1
      have h3 : sh l = 0 := by simp only [sh]; rw [h.odd l hpar]; simp
      have h4 : cor l = 0 := by simp only [cor]; rw [ite_eq_right_iff]; intro h5; subst h5; omega
      rw [h1, h3, h4]; linarith
    rcases lt_trichotomy l j with hl | hl | hl
    · -- above the bag
      have hl2 : l + 2 ≤ j := by omega
      have h4 : cor l = 0 := by simp only [cor]; rw [ite_eq_right_iff]; intro h5; omega
      set m := ρ * B ^ l / N with hm
      have h1 := level_bound h hB0 hR x l m (m + 1) 0 (Nat.zero_le _) (fun b hb => by
        rw [pow_zero, Nat.div_one, mul_one]
        have := Nat.lt_div_mul_add hN0 (a := ρ * B ^ l)
        calc ρ * B ^ l ≤ (m + 1) * N := by rw [add_mul, one_mul]; exact this.le
          _ ≤ b * N := Nat.mul_le_mul_right _ hb)
      have h2 : (m : ℝ) * size l ≤ sh l := by
        have h3 : (m : ℝ) * N ≤ ρ * B ^ l := by exact_mod_cast Nat.div_mul_le_self _ _
        simp only [sh]
        rw [le_div_iff₀ hNR]
        calc (m : ℝ) * size l * N = m * N * size l := by ring
          _ ≤ ρ * B ^ l * size l := by gcongr
          _ = _ := by ring
      have h5 : (#{w | lev w = l ∧ F x w = false ∧ m ≤ idx w ∧ idx w < m + 1} : ℝ) ≤ (N * B ^ (5 * l) : ℝ) / B ^ t := by
        rw [le_div_iff₀ (by positivity)]
        have h6 : #{w | lev w = l ∧ F x w = false ∧ m ≤ idx w ∧ idx w < m + 1} ≤ size l := by
          by_cases hml : m < B ^ l
          · rw [← h.card l m hml]
            refine card_le_card fun w hw => ?_
            simp only [mem_filter, mem_univ, true_and] at hw ⊢
            exact ⟨hw.1, by omega⟩
          · have : #{w | lev w = l ∧ F x w = false ∧ m ≤ idx w ∧ idx w < m + 1} = 0 := by
              rw [card_eq_zero, filter_eq_empty_iff]
              rintro w - ⟨h7, _, h8, _⟩
              have := h.idx_lt w; rw [h7] at this; omega
            omega
        have := (Nat.mul_le_mul_right (B ^ t) h6).trans (h.size_le l)
        exact_mod_cast this
      have h7 : (N * B ^ (5 * l) : ℝ) / B ^ t + (N * B ^ (5 * l) : ℝ) / B ^ (t + 10 + 9 * 0) ≤ D * (1 / 2) ^ (l - j + (j - l)) := by
        have e1 : (N * B ^ (5 * l) : ℝ) / B ^ (t + 10 + 9 * 0) ≤ (N * B ^ (5 * l) : ℝ) / B ^ t :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
        have e2 : (N * B ^ (5 * l) : ℝ) / B ^ t * B ^ (j - l - 1) ≤ (N * B ^ (5 * j) : ℝ) / B ^ (t + 9) := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have : (B : ℝ) ^ (5 * l) * B ^ (j - l - 1) * B ^ (t + 9) ≤ B ^ (5 * j) * B ^ t := by
            rw [← pow_add, ← pow_add, ← pow_add]
            exact pow_le_pow_right₀ (by linarith) (by omega)
          calc _ = (N : ℝ) * (B ^ (5 * l) * B ^ (j - l - 1) * B ^ (t + 9)) := by ring
            _ ≤ N * (B ^ (5 * j) * B ^ t) := by gcongr
            _ = _ := by ring
        have e3 : (1 : ℝ) ≤ B ^ (j - l - 1) * (1 / 2) ^ (j - l - 1) := by
          rw [← mul_pow]
          exact one_le_pow₀ (by linarith)
        calc _ ≤ 2 * ((N * B ^ (5 * l) : ℝ) / B ^ t) * 1 := by linarith
          _ ≤ 2 * ((N * B ^ (5 * l) : ℝ) / B ^ t) * (B ^ (j - l - 1) * (1 / 2) ^ (j - l - 1)) := by gcongr
          _ = 2 * ((N * B ^ (5 * l) : ℝ) / B ^ t * B ^ (j - l - 1)) * (1 / 2) ^ (j - l - 1) := by ring
          _ ≤ 2 * ((N * B ^ (5 * j) : ℝ) / B ^ (t + 9)) * (1 / 2) ^ (j - l - 1) := by gcongr
          _ = _ := by rw [hD, show l - j + (j - l) = (j - l - 1) + 1 by omega, pow_succ]; ring
      simp only [Z]
      rw [h4]
      linarith
    · -- the level of the bag
      subst hl
      have h1 := level_bound h hB0 hR x l a (a + 1) 0 (Nat.zero_le _) (fun b hb => by
        rw [pow_zero, Nat.div_one, mul_one]
        refine Nat.le_of_mul_le_mul_right ?_ hB0
        calc ρ * B ^ l * B = ρ * B ^ (l + 1) := by ring
          _ = (a * B + c) * N := hx
          _ ≤ ((a + 1) * B) * N := Nat.mul_le_mul_right _ (by rw [add_mul, one_mul]; omega)
          _ ≤ (b * B) * N := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb)
          _ = _ := by ring)
      have h2 : sh l = (a + c / B) * size l := by
        simp only [sh]
        rw [div_eq_iff hNR.ne']
        have : (ρ : ℝ) * B ^ l = (a + c / B) * N := by
          have h3 : (ρ : ℝ) * B ^ l * B = (a + c / B) * N * B := by
            calc _ = (ρ : ℝ) * B ^ (l + 1) := by ring
              _ = _ := by rw [hxR]; field_simp
          exact mul_right_cancel₀ hBpos.ne' h3
        calc (B : ℝ) ^ l * size l * ρ = (ρ * B ^ l) * size l := by ring
          _ = _ := by rw [this]; ring
      have h3 : #{w | lev w = l ∧ F x w = false ∧ a ≤ idx w ∧ idx w < a + 1} = #{w | lev w = l ∧ F x w = false ∧ idx w = a} := by
        congr 1; ext w; simp only [mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨h4, h5, h6, h7⟩; exact ⟨h4, h5, by omega⟩
        · rintro ⟨h4, h5, h6⟩; exact ⟨h4, h5, by omega, by omega⟩
      rw [h3] at h1
      have h7 : (N * B ^ (5 * l) : ℝ) / B ^ (t + 10 + 9 * 0) ≤ D := by
        have e0 : D = 4 * ((N * B ^ (5 * l) : ℝ) / B ^ (t + 9)) := by rw [hD]; ring
        rw [e0]
        have e1 : (N * B ^ (5 * l) : ℝ) / B ^ (t + 10 + 9 * 0) ≤ (N * B ^ (5 * l) : ℝ) / B ^ (t + 9) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
        have e2 : 0 ≤ (N * B ^ (5 * l) : ℝ) / B ^ (t + 9) := by positivity
        linarith
      simp only [Z, cor, eq_self_iff_true, ite_true, h2]
      rw [show l - l + (l - l) = 0 by omega, pow_zero, mul_one]
      linarith
    · -- below the bag
      have hl2 : j + 2 ≤ l := by omega
      have h4 : cor l = 0 := by simp only [cor]; rw [ite_eq_right_iff]; intro h5; omega
      set k := l - (j + 1) with hk
      have hxl : ρ * B ^ l = (a * B + c) * B ^ k * N := by
        calc ρ * B ^ l = ρ * B ^ (j + 1) * B ^ k := by rw [mul_assoc, ← pow_add]; congr 2; omega
          _ = _ := by rw [hx]; ring
      have h1 := level_bound h hB0 hR x l ((a * B + c) * B ^ k) ((a * B + c) * B ^ k) k (by omega) (fun b hb => by
        rw [hxl]
        refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
        exact (Nat.le_div_iff_mul_le (by positivity)).2 hb)
      have h2 : (((a * B + c) * B ^ k : ℕ) : ℝ) * size l = sh l := by
        simp only [sh]
        rw [eq_div_iff hNR.ne']
        have : (ρ : ℝ) * B ^ l = (((a * B + c) * B ^ k : ℕ) : ℝ) * N := by exact_mod_cast hxl
        calc (((a * B + c) * B ^ k : ℕ) : ℝ) * size l * N = (((a * B + c) * B ^ k : ℕ) : ℝ) * N * size l := by ring
          _ = _ := by rw [← this]; ring
      have h3 : #{w | lev w = l ∧ F x w = false ∧ (a * B + c) * B ^ k ≤ idx w ∧ idx w < (a * B + c) * B ^ k} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]; rintro w - ⟨_, _, h5, h6⟩; omega
      rw [h3, h2] at h1
      have h7 : (N * B ^ (5 * l) : ℝ) / B ^ (t + 10 + 9 * k) ≤ D * (1 / 2) ^ (l - j + (j - l)) := by
        have e2 : (N * B ^ (5 * l) : ℝ) / B ^ (t + 10 + 9 * k) * B ^ (l - j - 2) ≤ (N * B ^ (5 * j) : ℝ) / B ^ (t + 9) := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have : (B : ℝ) ^ (5 * l) * B ^ (l - j - 2) * B ^ (t + 9) ≤ B ^ (5 * j) * B ^ (t + 10 + 9 * k) := by
            rw [← pow_add, ← pow_add, ← pow_add]
            exact pow_le_pow_right₀ (by linarith) (by omega)
          calc _ = (N : ℝ) * (B ^ (5 * l) * B ^ (l - j - 2) * B ^ (t + 9)) := by ring
            _ ≤ N * (B ^ (5 * j) * B ^ (t + 10 + 9 * k)) := by gcongr
            _ = _ := by ring
        have e3 : (1 : ℝ) ≤ B ^ (l - j - 2) * (1 / 2) ^ (l - j - 2) := by
          rw [← mul_pow]; exact one_le_pow₀ (by linarith)
        calc _ = (N * B ^ (5 * l) : ℝ) / B ^ (t + 10 + 9 * k) * 1 := by ring
          _ ≤ (N * B ^ (5 * l) : ℝ) / B ^ (t + 10 + 9 * k) * (B ^ (l - j - 2) * (1 / 2) ^ (l - j - 2)) := by gcongr
          _ = ((N * B ^ (5 * l) : ℝ) / B ^ (t + 10 + 9 * k) * B ^ (l - j - 2)) * (1 / 2) ^ (l - j - 2) := by ring
          _ ≤ (N * B ^ (5 * j) : ℝ) / B ^ (t + 9) * (1 / 2) ^ (l - j - 2) := by gcongr
          _ = _ := by rw [hD, show l - j + (j - l) = (l - j - 2) + 1 + 1 by omega, pow_succ, pow_succ]; ring
      simp only [Z]
      rw [h4]
      push_cast at h1 ⊢
      linarith
  have hsum := sum_le_sum hone
  rw [sum_add_distrib, sum_add_distrib, hsZ, hssh, ← mul_sum] at hsum
  have hcor : ∑ l ∈ range (t + 1), cor l = (#{w | lev w = j ∧ F x w = false ∧ idx w = a} : ℝ) - c / B * size j := by
    simp only [cor]
    rw [sum_ite_eq' (range (t + 1)) j]
    rw [ite_eq_left (by rw [mem_range]; omega)]
  have h3 := mul_le_mul_of_nonneg_left (sum_half j (t + 1) (by omega)) hD0.le
  rw [hcor] at hsum
  have h4 : 12 * (N * B ^ (5 * j) : ℝ) / B ^ (t + 9) = D * 3 := by rw [hD]; ring
  rw [h4]
  linarith

end

end ShuffleSort
