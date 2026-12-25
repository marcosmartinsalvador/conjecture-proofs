import conjectures.infinite_chess_undecidable.Fast
import conjectures.infinite_chess_undecidable.Floor

namespace InfiniteChess
namespace Rays

/-! ### Single bits -/

theorem bi_eq {α : Type} (b : Bool) (x y : α) : bi b x y = if b = true then x else y := by cases b <;> rfl
theorem an_eq (x y : Bool) : an x y = (x && y) := by cases x <;> rfl
theorem beq_eq (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_eq]

theorem t_or (x y q : ℕ) : (Nat.lor x y).testBit q = (x.testBit q || y.testBit q) := Nat.testBit_or ..
theorem t_and (x y q : ℕ) : (Nat.land x y).testBit q = (x.testBit q && y.testBit q) := Nat.testBit_and ..
theorem t_xor (x y q : ℕ) : (Nat.xor x y).testBit q = (x.testBit q ^^ y.testBit q) := Nat.testBit_xor ..
theorem t_shl (x n q : ℕ) : (Nat.shiftLeft x n).testBit q = (decide (n ≤ q) && x.testBit (q - n)) := Nat.testBit_shiftLeft ..
theorem t_shr (x n q : ℕ) : (Nat.shiftRight x n).testBit q = x.testBit (n + q) := Nat.testBit_shiftRight ..

theorem bt_eq (m l : ℕ) : bt m l = m.testBit l := by
  unfold bt
  rw [beq_eq, Nat.testBit_eq_decide_div_mod_eq]
  have h1 : Nat.land (Nat.shiftRight m l) 1 = m / 2 ^ l % 2 := by
    change (m >>> l) &&& 1 = _
    rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  rw [h1]

theorem nb_eq (w i : ℕ) : nb w (4 * i) = cell w i := by
  change (w >>> (4 * i)) &&& (2 ^ 4 - 1) = (w >>> (4 * i)) % 2 ^ 4
  exact Nat.and_two_pow_sub_one_eq_mod ..

theorem t_ones (n : ℕ) : ∀ q, (ones n).testBit q = decide (q % 4 = 0 ∧ q < 4 * n) := by
  induction n with
  | zero => intro q; simp [ones]
  | succ n ih =>
    intro q
    unfold ones
    rw [show 16 * ones n + 1 = 2 ^ 4 * ones n + 1 by norm_num, Nat.testBit_two_pow_mul_add _ (by norm_num : 1 < 2 ^ 4), ih]
    split_ifs with h
    · have : ∀ q < 4, Nat.testBit 1 q = decide (q % 4 = 0 ∧ q < 4) := by decide
      rw [this q h]
      congr 1
      exact propext ⟨fun h1 => ⟨h1.1, by omega⟩, fun h1 => ⟨h1.1, h⟩⟩
    · congr 1
      exact propext ⟨fun h1 => by omega, fun h1 => by omega⟩

theorem t_O1 (t : ℕ) : O1.testBit (4 * t) = decide (t < 1024) := by
  rw [show O1 = ones 1024 by decide +kernel, t_ones]
  congr 1
  exact propext ⟨fun h => by omega, fun h => by omega⟩

theorem t_cell (w t : ℕ) {j : ℕ} (hj : j < 4) : w.testBit (4 * t + j) = (cell w t).testBit j := by
  rw [testBit_cell]; simp [hj]
theorem t_cell0 (w t : ℕ) : w.testBit (4 * t) = (cell w t).testBit 0 := t_cell w t (by norm_num : 0 < 4)

theorem by_cell {w t : ℕ} (P : ℕ → Bool → Prop) (h : ∀ c < 16, ∀ o, P c o) : P (cell w t) (decide (t < 1024)) :=
  h _ (cell_lt w t) _

theorem t_cell' (w t : ℕ) {j : ℕ} (hj : j < 4) : w.testBit (j + 4 * t) = (cell w t).testBit j := by
  rw [Nat.add_comm]; exact t_cell w t hj

theorem t_occ (w t : ℕ) : (occ w).testBit (4 * t) = decide (t < 1024 ∧ cell w t ≠ 0) := by
  unfold occ
  simp only [fc, t_and, t_or, t_shr, t_O1]
  rw [← Nat.add_assoc, t_cell0, t_cell' w t (by norm_num : 2 < 4), t_cell' w t (by norm_num : 1 < 4), Nat.add_comm 2 1,
    t_cell' w t (by norm_num : 1 + 2 < 4), Bool.decide_and]
  exact by_cell (fun c o => (((c.testBit 0 || c.testBit 2) || (c.testBit 1 || c.testBit (1 + 2))) && o) = (o && decide (c ≠ 0))) (by decide)

theorem t_tens (w t : ℕ) : (tens w).testBit (4 * t) = decide (t < 1024 ∧ cell w t = 10) := by
  unfold tens
  simp only [t_and, t_or, t_xor, t_shr, t_O1]
  rw [t_cell0, t_cell' w t (by norm_num : 2 < 4), t_cell' w t (by norm_num : 1 < 4), t_cell' w t (by norm_num : 3 < 4), Bool.decide_and]
  exact by_cell (fun c o => (c.testBit 3 && c.testBit 1 && ((c.testBit 0 || c.testBit 2) && o ^^ o)) = (o && decide (c = 10))) (by decide)

theorem t_eights (w t : ℕ) : (eights w).testBit (4 * t) = decide (t < 1024 ∧ cell w t = 8) := by
  unfold eights
  simp only [t_and, t_or, t_xor, t_shr, t_O1]
  rw [t_cell0, t_cell' w t (by norm_num : 2 < 4), t_cell' w t (by norm_num : 1 < 4), t_cell' w t (by norm_num : 3 < 4), Bool.decide_and]
  exact by_cell (fun c o => (c.testBit 3 && o && ((c.testBit 0 || (c.testBit 1 || c.testBit 2)) && o ^^ o)) = (o && decide (c = 8))) (by decide)

theorem t_high8 (w t : ℕ) : (high8 w).testBit (4 * t) = decide (t < 1024 ∧ 8 ≤ cell w t) := by
  unfold high8
  simp only [t_and, t_shr, t_O1]
  rw [t_cell' w t (by norm_num : 3 < 4), Bool.decide_and]
  exact by_cell (fun c o => (c.testBit 3 && o) = (o && decide (8 ≤ c))) (by decide)

/-! ### Rays -/

theorem low_zero {B q : ℕ} : B % 2 ^ q = 0 ↔ ∀ p < q, B.testBit p = false := by
  constructor
  · intro h p hp
    have h1 : (B % 2 ^ q).testBit p = false := by rw [h]; simp
    rw [Nat.testBit_mod_two_pow] at h1
    simpa [hp] using h1
  · intro h
    apply Nat.eq_of_testBit_eq
    intro p
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hp : p < q
    · simp [h p hp]
    · simp [hp]

theorem t_low {B q : ℕ} (hB : B ≠ 0) : (Nat.xor B (Nat.sub B 1)).testBit q = true ↔ ∀ p < q, B.testBit p = false := by
  rw [← low_zero, t_xor, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  change (decide _ ^^ decide ((B - 1) / 2 ^ q % 2 = 1)) = true ↔ _
  have h0 : 0 < 2 ^ q := Nat.two_pow_pos q
  generalize 2 ^ q = M at *
  have h1 := Nat.div_add_mod B M
  by_cases h : B % M = 0
  · have h2 : (B - 1) / M = B / M - 1 := by
      have h3 : 0 < B / M := by
        rcases Nat.eq_zero_or_pos (B / M) with h4 | h4
        · rw [h4, h] at h1; simp at h1; omega
        · exact h4
      obtain ⟨c, hc⟩ : ∃ c, B / M = c + 1 := ⟨B / M - 1, by omega⟩
      rw [hc] at h1 ⊢
      rw [h] at h1
      rw [Nat.add_sub_cancel]
      apply Nat.div_eq_of_lt_le
      · rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm] at h1; omega
      · rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm] at h1; rw [Nat.add_mul, Nat.one_mul]; omega
    have h3 : 0 < B / M := by
      rcases Nat.eq_zero_or_pos (B / M) with h4 | h4
      · rw [h4, h] at h1; simp at h1; omega
      · exact h4
    rw [h2]
    simp only [h, iff_true]
    by_cases h5 : B / M % 2 = 1
    · have : ¬ (B / M - 1) % 2 = 1 := by omega
      simp [h5, this]
    · have : (B / M - 1) % 2 = 1 := by omega
      simp [h5, this]
  · have h2 : (B - 1) / M = B / M := by
      apply Nat.div_eq_of_lt_le
      · rw [Nat.mul_comm]; omega
      · have := Nat.mod_lt B h0
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
    rw [h2]
    simp [h]

theorem t_TOP {q : ℕ} (h : q < 8400) : TOP.testBit q = false := by
  rw [show TOP = 2 ^ 8400 by decide +kernel, Nat.testBit_two_pow_of_ne (by omega)]

theorem rP_iff {oc P d i t : ℕ} (hd : 0 < d) (hd' : d ≤ 33) (hi : i < 1024)
    (hP : ∀ q, P.testBit q = true ↔ ∃ m, 1 ≤ m ∧ m ≤ 31 ∧ q = 4 * (m * d)) :
    (rP oc P (4 * i)).testBit (4 * t) = true ↔ ∃ m, 1 ≤ m ∧ m ≤ 31 ∧ t = i + m * d ∧
      ∀ l, 1 ≤ l → l < m → oc.testBit (4 * (i + l * d)) = false := by
  have hR : ∀ q, (Nat.shiftLeft P (4 * i)).testBit q = true ↔ ∃ m, 1 ≤ m ∧ m ≤ 31 ∧ q = 4 * (i + m * d) := by
    intro q
    rw [t_shl, Bool.and_eq_true, decide_eq_true_eq, hP]
    constructor
    · rintro ⟨h1, m, h2, h3, h4⟩; exact ⟨m, h2, h3, by omega⟩
    · rintro ⟨m, h2, h3, rfl⟩; exact ⟨by omega, m, h2, h3, by omega⟩
  have hB : Nat.lor (Nat.land oc (Nat.shiftLeft P (4 * i))) TOP ≠ 0 := by
    intro h
    have h1 := t_or (Nat.land oc (Nat.shiftLeft P (4 * i))) TOP 8400
    rw [h, show TOP = 2 ^ 8400 by decide +kernel, Nat.testBit_two_pow_self] at h1
    simp at h1
  unfold rP
  simp only [fc]
  rw [t_and, Bool.and_eq_true, hR, t_low hB]
  constructor
  · rintro ⟨⟨m, h1, h2, h3⟩, h4⟩
    refine ⟨m, h1, h2, by omega, fun l h5 h6 => ?_⟩
    have h7 : l * d < m * d := (Nat.mul_lt_mul_right hd).2 h6
    have h8 := h4 (4 * (i + l * d)) (by omega)
    rw [t_or, t_and, (hR _).2 ⟨l, h5, by omega, rfl⟩] at h8
    simp at h8; exact h8.1
  · rintro ⟨m, h1, h2, rfl, h4⟩
    refine ⟨⟨m, h1, h2, rfl⟩, fun p hp => ?_⟩
    have h9 : m * d ≤ 31 * 33 := Nat.mul_le_mul h2 hd'
    rw [t_or, t_and, t_TOP (by omega), Bool.or_false]
    by_contra h5
    rw [Bool.not_eq_false, Bool.and_eq_true, hR] at h5
    obtain ⟨h5, l, h6, h7, rfl⟩ := h5
    have h8 : l < m := by
      by_contra h8
      have := Nat.mul_le_mul_right d (not_lt.1 h8)
      omega
    rw [h4 l h6 h8] at h5
    simp at h5

theorem t_sme {x y e k : ℕ} (h : ∀ q, x.testBit q = true ↔ ∃ l < k, y.testBit (q + l * e) = true) {n : ℕ} (hn : n = k * e) :
    ∀ q, (sme n x).testBit q = true ↔ ∃ l < 2 * k, y.testBit (q + l * e) = true := by
  intro q
  subst hn
  unfold sme
  rw [t_or, t_shr, Bool.or_eq_true, h, h]
  constructor
  · rintro (⟨l, h1, h2⟩ | ⟨l, h1, h2⟩)
    · exact ⟨l, by omega, h2⟩
    · refine ⟨k + l, by omega, ?_⟩
      rw [← h2]; congr 1; ring
  · rintro ⟨l, h1, h2⟩
    by_cases h3 : l < k
    · exact Or.inl ⟨l, h3, h2⟩
    · refine Or.inr ⟨l - k, by omega, ?_⟩
      obtain ⟨c, rfl⟩ : ∃ c, l = k + c := ⟨l - k, by omega⟩
      rw [← h2, Nat.add_sub_cancel_left]; congr 1; ring

theorem rN_iff {oc N d i t : ℕ} (hd : 0 < d) (hN : ∀ q, N.testBit q = true ↔ ∃ m, m ≤ 30 ∧ q = 4 * (m * d)) :
    (rN oc N (124 * d) (4 * i) (4 * d)).testBit (4 * t) = true ↔ ∃ m, 1 ≤ m ∧ m ≤ 31 ∧ t + m * d = i ∧
      ∀ l c, 1 ≤ l → l < m → c + l * d = i → oc.testBit (4 * c) = false := by
  have hR : ∀ q, (Nat.shiftRight (Nat.shiftLeft N (4 * i)) (124 * d)).testBit q = true ↔ ∃ m, 1 ≤ m ∧ m ≤ 31 ∧ q + 4 * (m * d) = 4 * i := by
    intro q
    rw [t_shr, t_shl, Bool.and_eq_true, decide_eq_true_eq, hN]
    constructor
    · rintro ⟨h1, m, h2, h3⟩
      refine ⟨31 - m, by omega, by omega, ?_⟩
      have : (31 - m) * d + m * d = 31 * d := by rw [← Nat.add_mul]; congr 1; omega
      omega
    · rintro ⟨m, h2, h3, h4⟩
      have : (31 - m) * d + m * d = 31 * d := by rw [← Nat.add_mul]; congr 1; omega
      exact ⟨by omega, 31 - m, by omega, by omega⟩
  unfold rN
  simp only [fc]
  generalize hRR : Nat.shiftRight (Nat.shiftLeft N (4 * i)) (124 * d) = R at hR
  have h0 : ∀ q, (Nat.shiftRight (Nat.land oc R) (4 * d)).testBit q = true ↔
      ∃ l < 1, (Nat.land oc R).testBit (q + 4 * d + l * (4 * d)) = true := by
    intro q
    rw [t_shr, Nat.add_comm]
    exact ⟨fun h => ⟨0, by omega, by simpa using h⟩, by rintro ⟨l, h1, h2⟩; obtain rfl : l = 0 := by omega
                                                        simpa using h2⟩
  have h0' : ∀ q, (Nat.shiftRight (Nat.land oc R) (4 * d)).testBit q = true ↔
      ∃ l < 1, (Nat.shiftRight (Nat.land oc R) (4 * d)).testBit (q + l * (4 * d)) = true := by
    intro q
    exact ⟨fun h => ⟨0, by omega, by simpa using h⟩, by rintro ⟨l, h1, h2⟩; obtain rfl : l = 0 := by omega
                                                        simpa using h2⟩
  have h1 := t_sme (n := 4 * d) h0' (by ring)
  have h2 := t_sme (n := Nat.mul 2 (4 * d)) h1 (by change 2 * (4 * d) = _; ring)
  have h3 := t_sme (n := Nat.mul 4 (4 * d)) h2 (by change 4 * (4 * d) = _; ring)
  have h4 := t_sme (n := Nat.mul 8 (4 * d)) h3 (by change 8 * (4 * d) = _; ring)
  have h5 := t_sme (n := Nat.mul 16 (4 * d)) h4 (by change 16 * (4 * d) = _; ring)
  generalize sme (Nat.mul 16 (4 * d)) _ = Q at h5
  rw [t_xor, t_and]
  constructor
  · intro h
    have h6 : R.testBit (4 * t) = true := by
      by_contra h6; rw [Bool.not_eq_true] at h6; rw [h6] at h; simp at h
    rw [h6] at h
    have h7 : Q.testBit (4 * t) = false := by simpa using h
    obtain ⟨m, h8, h9, h10⟩ := (hR _).1 h6
    refine ⟨m, h8, h9, by omega, fun l c h11 h12 h13 => ?_⟩
    by_contra h14
    rw [Bool.not_eq_false] at h14
    have h15 : Q.testBit (4 * t) = true := by
      refine (h5 _).2 ⟨m - l - 1, by omega, ?_⟩
      have e : (m - l - 1) * d + d + l * d = m * d := by
        obtain ⟨z, rfl⟩ : ∃ z, m = z + 1 + l := ⟨m - l - 1, by omega⟩
        rw [show z + 1 + l - l - 1 = z by omega]; ring
      rw [t_shr, t_and, show 4 * d + (4 * t + (m - l - 1) * (4 * d)) = 4 * c by
        have : (m - l - 1) * (4 * d) = 4 * ((m - l - 1) * d) := by ring
        omega, h14, (hR _).2 ⟨l, h11, by omega, by omega⟩]
      rfl
    rw [h7] at h15; simp at h15
  · rintro ⟨m, h8, h9, h10, h11⟩
    rw [(hR _).2 ⟨m, h8, h9, by omega⟩]
    have h7 : Q.testBit (4 * t) = false := by
      by_contra h12
      rw [Bool.not_eq_false, h5] at h12
      obtain ⟨l, h13, h14⟩ := h12
      rw [t_shr, t_and, Bool.and_eq_true, hR] at h14
      obtain ⟨h14, l', h15, h16, h17⟩ := h14
      have e : l * (4 * d) = 4 * (l * d) := by ring
      have h18 : l' < m := by
        by_contra h18
        have := Nat.mul_le_mul_right d (not_lt.1 h18)
        omega
      have h19 := h11 l' (t + (l * d + d)) h15 h18 (by omega)
      rw [show 4 * (t + (l * d + d)) = 4 * d + (4 * t + l * (4 * d)) by omega] at h19
      rw [h19] at h14; simp at h14
    rw [h7]; rfl

/-- Bits at `4 d`, `8 d`, ..., `4 n d`. -/
def gp (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => Nat.shiftLeft (Nat.lor (gp d n) 1) (4 * d)

theorem t_one (q : ℕ) : Nat.testBit 1 q = decide (q = 0) := by
  cases q with
  | zero => rfl
  | succ q => rw [Nat.testBit_succ]; simp

theorem t_gp (d n : ℕ) : ∀ q, (gp d n).testBit q = true ↔ ∃ m, 1 ≤ m ∧ m ≤ n ∧ q = 4 * (m * d) := by
  induction n with
  | zero => intro q; simp only [gp, Nat.zero_testBit, Bool.false_eq_true, false_iff]; rintro ⟨m, h1, h2, -⟩; omega
  | succ n ih =>
    intro q
    unfold gp
    rw [t_shl, t_or, t_one, Bool.and_eq_true, Bool.or_eq_true, ih, decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, ⟨m, h2, h3, h4⟩ | h2⟩
      · exact ⟨m + 1, by omega, by omega, by rw [Nat.add_mul]; omega⟩
      · exact ⟨1, by omega, by omega, by omega⟩
    · rintro ⟨m, h1, h2, rfl⟩
      obtain ⟨c, rfl⟩ : ∃ c, m = c + 1 := ⟨m - 1, by omega⟩
      rw [Nat.add_mul, Nat.one_mul]
      refine ⟨by omega, ?_⟩
      rcases Nat.eq_zero_or_pos c with rfl | h3
      · right; omega
      · left; exact ⟨c, h3, by omega, by omega⟩

theorem t_gp0 (d n q : ℕ) : (Nat.lor (gp d n) 1).testBit q = true ↔ ∃ m, m ≤ n ∧ q = 4 * (m * d) := by
  rw [t_or, t_one, Bool.or_eq_true, t_gp, decide_eq_true_eq]
  constructor
  · rintro (⟨m, -, h, rfl⟩ | rfl)
    · exact ⟨m, h, rfl⟩
    · exact ⟨0, by omega, by simp⟩
  · rintro ⟨m, h, rfl⟩
    rcases Nat.eq_zero_or_pos m with rfl | h1
    · right; simp
    · left; exact ⟨m, h1, h, rfl⟩

theorem P1_spec : ∀ q, P1.testBit q = true ↔ ∃ m, 1 ≤ m ∧ m ≤ 31 ∧ q = 4 * (m * 1) := by
  rw [show P1 = gp 1 31 by decide +kernel]; exact t_gp 1 31
theorem N1_spec : ∀ q, N1.testBit q = true ↔ ∃ m, m ≤ 30 ∧ q = 4 * (m * 1) := by
  rw [show N1 = Nat.lor (gp 1 30) 1 by decide +kernel]; exact t_gp0 1 30
theorem P32_spec : ∀ q, P32.testBit q = true ↔ ∃ m, 1 ≤ m ∧ m ≤ 31 ∧ q = 4 * (m * 32) := by
  rw [show P32 = gp 32 31 by decide +kernel]; exact t_gp 32 31
theorem N32_spec : ∀ q, N32.testBit q = true ↔ ∃ m, m ≤ 30 ∧ q = 4 * (m * 32) := by
  rw [show N32 = Nat.lor (gp 32 30) 1 by decide +kernel]; exact t_gp0 32 30
theorem P33_spec : ∀ q, P33.testBit q = true ↔ ∃ m, 1 ≤ m ∧ m ≤ 31 ∧ q = 4 * (m * 33) := by
  rw [show P33 = gp 33 31 by decide +kernel]; exact t_gp 33 31
theorem N33_spec : ∀ q, N33.testBit q = true ↔ ∃ m, m ≤ 30 ∧ q = 4 * (m * 33) := by
  rw [show N33 = Nat.lor (gp 33 30) 1 by decide +kernel]; exact t_gp0 33 30
theorem P31_spec : ∀ q, P31.testBit q = true ↔ ∃ m, 1 ≤ m ∧ m ≤ 31 ∧ q = 4 * (m * 31) := by
  rw [show P31 = gp 31 31 by decide +kernel]; exact t_gp 31 31
theorem N31_spec : ∀ q, N31.testBit q = true ↔ ∃ m, m ≤ 30 ∧ q = 4 * (m * 31) := by
  rw [show N31 = Nat.lor (gp 31 30) 1 by decide +kernel]; exact t_gp0 31 30

/-- `t` is `m` steps from `i` in direction `D`, and the squares in between are free. -/
def Way (oc : ℕ) (D : Dir) (i t m : ℕ) : Prop :=
  1 ≤ m ∧ m ≤ 31 ∧ t + m * D.2 = i + m * D.1 ∧
    ∀ l c, 1 ≤ l → l < m → c + l * D.2 = i + l * D.1 → oc.testBit (4 * c) = false

theorem ray_iff {oc i t : ℕ} {D : Dir} (hD : D ∈ dirs) (hi : i < 1024) :
    (ray oc (4 * i) D).testBit (4 * t) = true ↔ ∃ m, Way oc D i t m := by
  have hp : ∀ {d P : ℕ}, 0 < d → d ≤ 33 → (∀ q, P.testBit q = true ↔ ∃ m, 1 ≤ m ∧ m ≤ 31 ∧ q = 4 * (m * d)) →
      ((rP oc P (4 * i)).testBit (4 * t) = true ↔ ∃ m, Way oc (d, 0) i t m) := by
    intro d P h1 h2 h3
    rw [rP_iff h1 h2 hi h3]
    refine exists_congr fun m => and_congr_right fun _ => and_congr_right fun _ => and_congr (by simp) ?_
    exact ⟨fun h l c h4 h5 h6 => by rw [show c = i + l * d by simpa using h6]; exact h l h4 h5,
      fun h l h4 h5 => h l _ h4 h5 (by simp)⟩
  have hn : ∀ {d N : ℕ}, 0 < d → (∀ q, N.testBit q = true ↔ ∃ m, m ≤ 30 ∧ q = 4 * (m * d)) →
      ((rN oc N (124 * d) (4 * i) (4 * d)).testBit (4 * t) = true ↔ ∃ m, Way oc (0, d) i t m) := by
    intro d N h1 h3
    rw [rN_iff h1 h3]
    refine exists_congr fun m => and_congr_right fun _ => and_congr_right fun _ => and_congr (by simp) ?_
    exact ⟨fun h l c h4 h5 h6 => h l c h4 h5 (by simpa using h6), fun h l c h4 h5 h6 => h l c h4 h5 (by simpa using h6)⟩
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hp (d := 1) (by norm_num) (by norm_num) P1_spec
  · exact hn (d := 1) (by norm_num) N1_spec
  · exact hp (d := 32) (by norm_num) (by norm_num) P32_spec
  · exact hn (d := 32) (by norm_num) N32_spec
  · exact hp (d := 33) (by norm_num) (by norm_num) P33_spec
  · exact hn (d := 33) (by norm_num) N33_spec
  · exact hp (d := 31) (by norm_num) (by norm_num) P31_spec
  · exact hn (d := 31) (by norm_num) N31_spec

theorem t_orthR (oc i q : ℕ) : (orthR oc i).testBit q = true ↔ ∃ D ∈ orth, (ray oc i D).testBit q = true := by
  unfold orthR orth
  simp only [t_or, Bool.or_eq_true, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  rw [or_assoc]; rfl
theorem t_diagR (oc i q : ℕ) : (diagR oc i).testBit q = true ↔ ∃ D ∈ diag, (ray oc i D).testBit q = true := by
  unfold diagR diag
  simp only [t_or, Bool.or_eq_true, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  rw [or_assoc]; rfl
theorem t_allR (oc i q : ℕ) : (allR oc i).testBit q = true ↔ ∃ D ∈ dirs, (ray oc i D).testBit q = true := by
  unfold allR
  rw [t_or, Bool.or_eq_true, t_orthR, t_diagR]
  constructor
  · rintro (⟨D, h, h1⟩ | ⟨D, h, h1⟩)
    · exact ⟨D, orth_sub h, h1⟩
    · exact ⟨D, diag_sub h, h1⟩
  · rintro ⟨D, h, h1⟩
    have h2 : ∀ D ∈ dirs, D ∈ orth ∨ D ∈ diag := by decide
    rcases h2 D h with h3 | h3
    · exact Or.inl ⟨D, h3, h1⟩
    · exact Or.inr ⟨D, h3, h1⟩

/-! ### Tables of squares -/

/-- `f` holds below `n`. -/
noncomputable def allB (f : ℕ → Bool) (n : ℕ) : Bool := Nat.rec true (fun n ih => an (f n) ih) n

theorem allB_spec {f : ℕ → Bool} {n : ℕ} (h : allB f n = true) : ∀ t < n, f t = true := by
  induction n with
  | zero => intro t ht; omega
  | succ n ih =>
    have h1 : an (f n) (allB f n) = true := h
    rw [an_eq, Bool.and_eq_true] at h1
    intro t ht
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h2 | rfl
    · exact ih h1.2 t h2
    · exact h1.1

noncomputable def innB (m i : ℕ) : Bool :=
  an (Nat.ble m (Nat.mod i 32)) (an (Nat.ble (Nat.add (Nat.mod i 32) m) 31) (an (Nat.ble m (Nat.div i 32)) (Nat.ble (Nat.add (Nat.div i 32) m) 31)))

theorem innB_iff (m i : ℕ) : innB m i = true ↔ Inner m i := by
  unfold innB Inner
  simp only [an_eq, Bool.and_eq_true, Nat.ble_eq]
  rfl

theorem inn_spec {X m : ℕ} (hX : X < 2 ^ 1024) (h : allB (fun t => Bool.not (Bool.xor (bt X t) (innB m t))) 1024 = true) {t : ℕ}
    (ht : bt X t = true) : Inner m t := by
  by_cases h1 : t < 1024
  · have := allB_spec h t h1
    rw [ht] at this
    exact (innB_iff m t).1 (by simpa using this)
  · rw [bt_eq, Nat.testBit_lt_two_pow (lt_of_lt_of_le hX (Nat.pow_le_pow_right (by norm_num) (not_lt.1 h1)))] at ht
    simp at ht

theorem I2_spec {t : ℕ} : bt I2 t = true → Inner 2 t := inn_spec (by decide +kernel) (by decide +kernel)
theorem I3_spec {t : ℕ} : bt I3 t = true → Inner 3 t := inn_spec (by decide +kernel) (by decide +kernel)
theorem I5_spec {t : ℕ} : bt I5 t = true → Inner 5 t := inn_spec (by decide +kernel) (by decide +kernel)

theorem t_BD {t : ℕ} (ht : t < 1024) (h : ¬ Inner 1 t) : BD.testBit (4 * t) = true := by
  have h1 : allB (fun t => Bool.or (bt BD (Nat.mul 4 t)) (innB 1 t)) 1024 = true := by decide +kernel
  have h2 := allB_spec h1 t ht
  rw [← innB_iff, Bool.not_eq_true] at h
  rw [h, bt_eq] at h2
  simpa using h2

/-- The border of the window is full. -/
def Full (w : ℕ) : Prop := ∀ i < 1024, ¬ Inner 1 i → cell w i ≠ 0

theorem full_of {w : ℕ} (h : Nat.beq (Nat.land (occ w) BD) BD = true) : Full w := by
  intro i hi h1
  rw [beq_eq, decide_eq_true_eq] at h
  have h2 := t_and (occ w) BD (4 * i)
  rw [h, t_BD hi h1, Bool.and_true, t_occ] at h2
  exact (of_decide_eq_true h2.symm).2

/-! ### The steps of the king and of the queens -/

theorem itr_succ (D : Dir) : ∀ (m i : ℕ), itr D (m + 1) i = stp D (itr D m i)
  | 0, _ => rfl
  | m + 1, i => by
    change itr D (m + 1) (stp D i) = _
    rw [itr_succ D m]; rfl

theorem stp_num {D : Dir} (hD : D ∈ dirs) {i : ℕ} (hi : Inner 1 i) : stp D i + D.2 = i + D.1 := by
  unfold Inner at hi
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [stp] <;> omega

theorem itr_num {w : ℕ} (hw : Full w) {D : Dir} (hD : D ∈ dirs) {i : ℕ} (hi : Inner 1 i) : ∀ m,
    (∀ l, 1 ≤ l → l ≤ m → cell w (itr D l i) = 0) → Inner 1 (itr D m i) ∧ itr D m i + m * D.2 = i + m * D.1 := by
  intro m
  induction m with
  | zero => intro _; exact ⟨hi, by simp [itr]⟩
  | succ m ih =>
    intro h
    obtain ⟨h1, h2⟩ := ih fun l h3 h4 => h l h3 (by omega)
    have h3 := h (m + 1) (by omega) le_rfl
    rw [itr_succ] at h3 ⊢
    refine ⟨?_, ?_⟩
    · by_contra h4
      exact hw _ (stp_inner hD h1).lt h4 h3
    · have := stp_num hD h1
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.one_mul]; omega

theorem few {D : Dir} (hD : D ∈ dirs) {i t m : ℕ} (hi : i < 1024) (ht : t < 1024) (h : t + m * D.2 = i + m * D.1)
    (h1 : ∀ l, 1 ≤ l → l < m → ∃ c, Inner 1 c ∧ c + l * D.2 = i + l * D.1) (h2 : Inner 1 i) (h3 : Inner 0 t) : m ≤ 31 := by
  by_contra h4
  obtain ⟨c, h5, h6⟩ := h1 31 (by omega) (by omega)
  obtain ⟨c', h7, h8⟩ := h1 1 (by omega) (by omega)
  have h2' := h2
  unfold Inner at h2'
  obtain ⟨c1, h9, h10⟩ := h1 (31 - i % 32) (by omega) (by omega)
  obtain ⟨c2, h11, h12⟩ := h1 (i % 32) (by omega) (by omega)
  unfold Inner at h2 h5 h7 h9 h11
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at h6 h8 h10 h12 <;> omega

/-- After `m` empty squares: the next one. -/
theorem way_of {w : ℕ} (hw : Full w) {D : Dir} (hD : D ∈ dirs) {i : ℕ} (hi : Inner 1 i) {m : ℕ}
    (h : ∀ l, 1 ≤ l → l ≤ m → cell w (itr D l i) = 0) :
    Way (occ w) D i (itr D (m + 1) i) (m + 1) ∧ itr D (m + 1) i < 1024 := by
  have h1 := itr_num hw hD hi m h
  have h2 : Inner 0 (itr D (m + 1) i) := by rw [itr_succ]; exact stp_inner hD h1.1
  have h3 : itr D (m + 1) i + (m + 1) * D.2 = i + (m + 1) * D.1 := by
    rw [itr_succ, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.one_mul]
    have := stp_num hD h1.1
    omega
  refine ⟨⟨by omega, ?_, h3, ?_⟩, h2.lt⟩
  · exact few hD hi.lt h2.lt h3 (fun l h4 h5 => ⟨itr D l i, itr_num hw hD hi l fun l' h6 h7 => h l' h6 (by omega)⟩) hi h2
  · intro l c h4 h5 h6
    have h7 := (itr_num hw hD hi l fun l' h6 h7 => h l' h6 (by omega)).2
    obtain rfl : c = itr D l i := by omega
    rw [t_occ, h l h4 (by omega)]; simp

theorem not_all {w : ℕ} (hw : Full w) {D : Dir} (hD : D ∈ dirs) {i : ℕ} (hi : Inner 1 i)
    (h : ∀ l, 1 ≤ l → l ≤ 32 → cell w (itr D l i) = 0) : False := by
  have := (way_of hw hD hi (m := 32) h).1.2.1
  omega

theorem walk_itr (w : ℕ) (D : Dir) : ∀ n i, (∃ m < n, (∀ l, 1 ≤ l → l ≤ m → cell w (itr D l i) = 0) ∧
    cell w (itr D (m + 1) i) ≠ 0 ∧ walk w D n i = itr D (m + 1) i) ∨ ∀ l, 1 ≤ l → l ≤ n → cell w (itr D l i) = 0 := by
  intro n
  induction n with
  | zero => intro i; right; intro l h1 h2; omega
  | succ n ih =>
    intro i
    by_cases h : cell w (stp D i) = 0
    · have h0 : ∀ m, (∀ l, 1 ≤ l → l ≤ m → cell w (itr D l (stp D i)) = 0) → ∀ l, 1 ≤ l → l ≤ m + 1 → cell w (itr D l i) = 0 := by
        intro m h1 l h2 h3
        obtain ⟨c, rfl⟩ : ∃ c, l = c + 1 := ⟨l - 1, by omega⟩
        rcases Nat.eq_zero_or_pos c with rfl | h4
        · exact h
        · exact h1 c h4 (by omega)
      rcases ih (stp D i) with ⟨m, h1, h2, h3, h4⟩ | h1
      · left
        exact ⟨m + 1, by omega, h0 m h2, h3, by simp only [walk, h, ↓reduceIte]; exact h4⟩
      · right; exact h0 n h1
    · left
      exact ⟨0, by omega, fun l h1 h2 => by omega, h, by simp only [walk, h, ↓reduceIte]; rfl⟩

theorem walk_way {w : ℕ} (hw : Full w) {D : Dir} (hD : D ∈ dirs) {i : ℕ} (hi : Inner 1 i) :
    ∃ m, Way (occ w) D i (walk w D 32 i) m ∧ walk w D 32 i < 1024 ∧ cell w (walk w D 32 i) ≠ 0 := by
  rcases walk_itr w D 32 i with ⟨m, h1, h2, h3, h4⟩ | h1
  · rw [h4]
    obtain ⟨h5, h6⟩ := way_of hw hD hi h2
    exact ⟨m + 1, h5, h6, h3⟩
  · exact (not_all hw hD hi h1).elim

/-- What `look` finds on the square `t`. -/
def Ev (L : Lines) (st : St) (D : Dir) (t : ℕ) (x : St) : Prop :=
  (cell st.w t < 8 ∧ (cell st.w t = 0 ∨ Inner 1 t) ∧ x ∈ land L st t) ∨ (cell st.w t < 8 ∧ ¬ Inner 1 t) ∨
    (cell st.w t = 8 ∧ x ∈ exitQ st (lineOf L t D)) ∨ (8 < cell st.w t ∧ cell st.w t ≠ 13 ∧ x ∈ disc L st t D)

theorem look_itr {L : Lines} {st : St} {D : Dir} {x : St} : ∀ n i, x ∈ look L st D n i →
    (∃ m < n, (∀ l, 1 ≤ l → l ≤ m → cell st.w (itr D l i) = 0) ∧ Ev L st D (itr D (m + 1) i) x) ∨
      ∀ l, 1 ≤ l → l ≤ n → cell st.w (itr D l i) = 0 := by
  intro n
  induction n with
  | zero => intro i _; right; intro l h1 h2; omega
  | succ n ih =>
    intro i hx
    unfold look at hx
    have now : Ev L st D (stp D i) x → (∃ m < n + 1, (∀ l, 1 ≤ l → l ≤ m → cell st.w (itr D l i) = 0) ∧ Ev L st D (itr D (m + 1) i) x) ∨
      ∀ l, 1 ≤ l → l ≤ n + 1 → cell st.w (itr D l i) = 0 := fun h => Or.inl ⟨0, by omega, fun l h1 h2 => by omega, h⟩
    split_ifs at hx with h1 h2 h3 h4 h5
    · rcases List.mem_append.1 hx with hx | hx
      · exact now (Or.inl ⟨by omega, Or.inl h1, hx⟩)
      · have h0 : ∀ m, (∀ l, 1 ≤ l → l ≤ m → cell st.w (itr D l (stp D i)) = 0) → ∀ l, 1 ≤ l → l ≤ m + 1 → cell st.w (itr D l i) = 0 := by
          intro m h3 l h4 h5
          obtain ⟨c, rfl⟩ : ∃ c, l = c + 1 := ⟨l - 1, by omega⟩
          rcases Nat.eq_zero_or_pos c with rfl | h4
          · exact h1
          · exact h3 c h4 (by omega)
        rcases ih _ hx with ⟨m, h2, h3, h4⟩ | h2
        · exact Or.inl ⟨m + 1, by omega, h0 m h3, h4⟩
        · exact Or.inr (h0 n h2)
    · exact now (Or.inl ⟨h2, Or.inr h3, hx⟩)
    · exact now (Or.inr (Or.inl ⟨h2, h3⟩))
    · exact now (Or.inr (Or.inr (Or.inl ⟨h4, hx⟩)))
    · simp at hx
    · exact now (Or.inr (Or.inr (Or.inr ⟨by omega, h5, hx⟩)))

theorem look_way {L : Lines} {st : St} (hw : Full st.w) {D : Dir} (hD : D ∈ dirs) {i : ℕ} (hi : Inner 1 i) {x : St}
    (hx : x ∈ look L st D 32 i) : ∃ t m, t < 1024 ∧ Way (occ st.w) D i t m ∧ Ev L st D t x := by
  rcases look_itr 32 i hx with ⟨m, h1, h2, h3⟩ | h1
  · obtain ⟨h5, h6⟩ := way_of hw hD hi h2
    exact ⟨_, m + 1, h6, h5, h3⟩
  · exact (not_all hw hD hi h1).elim

def rev (D : Dir) : Dir := (D.2, D.1)
theorem rev_mem {D : Dir} : D ∈ dirs → rev D ∈ dirs := by revert D; decide

theorem Way.rev {oc i t m : ℕ} {D : Dir} (hD : D ∈ dirs) (h : Way oc D i t m) : Way oc (rev D) t i m := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3.symm, fun l c h5 h6 h7 => h4 (m - l) c (by omega) (by omega) ?_⟩
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Rays.rev] at h7 <;> simp only at h3 ⊢ <;> omega

theorem Way.tail {oc i t m c : ℕ} {D : Dir} (h : Way oc D i t (m + 1)) (hm : 1 ≤ m) (hc : c + D.2 = i + D.1) : Way oc D c t m := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.one_mul] at h3
  refine ⟨hm, by omega, by omega, fun l c' h5 h6 h7 => h4 (l + 1) c' (by omega) (by omega) ?_⟩
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.one_mul]; omega

theorem reach_of {w : ℕ} (hw : Full w) {D : Dir} (hD : D ∈ dirs) {t : ℕ} : ∀ n m i, m ≤ n → Inner 1 i →
    Way (occ w) D i t m → reach w D t n i = true := by
  intro n
  induction n with
  | zero => intro m i h1 h2 h3; have := h3.1; omega
  | succ n ih =>
    intro m i h1 h2 h3
    have h4 := stp_num hD h2
    unfold reach
    rw [decide_eq_true_eq]
    obtain ⟨c, rfl⟩ : ∃ c, m = c + 1 := ⟨m - 1, by have := h3.1; omega⟩
    rcases Nat.eq_zero_or_pos c with rfl | h5
    · left; have := h3.2.2.1; simp only [Nat.zero_add, Nat.one_mul] at this; omega
    · right
      have h6 := h3.2.2.2 1 (stp D i) le_rfl (by omega) (by simpa using h4)
      have h7 := (stp_inner hD h2).lt
      rw [t_occ] at h6
      have h8 : cell w (stp D i) = 0 := by simpa [h7] using h6
      have h9 : Inner 1 (stp D i) := by by_contra h9; exact hw _ h7 h9 h8
      exact ⟨h8, h9, ih c _ (by omega) h9 (h3.tail h5 h4)⟩

/-! ### Lines -/

theorem lnF_eq (L : Lines) (j : ℕ) (D : Dir) : lnF L (4 * j) D = lineOf L j D := by
  unfold lineOf lnF
  generalize 2 = n
  induction L generalizing n with
  | nil => rfl
  | cons x L ih =>
    unfold lineAux
    rw [← ih]
    change bi (an (Nat.beq (Nat.mul 4 x.1) (4 * j)) (an (Nat.beq x.2.1 D.1) (Nat.beq x.2.2 D.2))) n _ = _
    rw [bi_eq, an_eq, an_eq, beq_eq, beq_eq, beq_eq]
    have h1 : (Nat.mul 4 x.1 = 4 * j) ↔ x.1 = j := by change 4 * x.1 = 4 * j ↔ _; omega
    have h2 : x.2 = D ↔ x.2.1 = D.1 ∧ x.2.2 = D.2 := Prod.ext_iff
    simp only [Bool.and_eq_true, decide_eq_true_eq, h1, h2]

theorem lineAux_pos {L : Lines} {x : ℕ × Dir} (hx : x ∈ L) : ∀ n, 0 < n → lineAux L x.1 x.2 n ≠ 0 := by
  induction L with
  | nil => simp at hx
  | cons y L ih =>
    intro n hn
    unfold lineAux
    split_ifs with h
    · omega
    · rcases List.mem_cons.1 hx with rfl | h1
      · exact absurd ⟨rfl, rfl⟩ h
      · exact ih h1 _ (by omega)

theorem own_bit {L : Lines} {a j S : ℕ} {E : Dir} (hS : S.testBit (4 * j) = true) (h : lineOf L j E = 0 ∨ lineOf L j E = a) :
    (own L a E S).testBit (4 * j) = true := by
  unfold own
  have key : ∀ M : Lines, M ⊆ L → (List.rec (motive := fun _ => ℕ) S (fun x _ ih => bi (an (an (Nat.beq x.2.1 E.1) (Nat.beq x.2.2 E.2))
      (Bool.not (Nat.beq (lnF L (Nat.mul 4 x.1) x.2) a)))
      (Nat.xor ih (Nat.land ih (Nat.shiftLeft 1 (Nat.mul 4 x.1)))) ih) M).testBit (4 * j) = true := by
    intro M
    induction M with
    | nil => intro _; exact hS
    | cons x M ih =>
      intro hM
      have h1 := ih fun y hy => hM (List.mem_cons_of_mem _ hy)
      change Nat.testBit (bi _ _ _) _ = true
      rw [bi_eq]
      split_ifs with h2
      · rw [t_xor, t_and, h1, t_shl, t_one]
        rw [an_eq, an_eq, beq_eq, beq_eq, beq_eq] at h2
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h2
        obtain ⟨⟨h3, h4⟩, h5⟩ := h2
        have h6 : x.2 = E := Prod.ext h3 h4
        have h7 : x.1 ≠ j := by
          rintro rfl
          have h8 : lnF L (Nat.mul 4 x.1) x.2 = lineOf L x.1 x.2 := lnF_eq L x.1 x.2
          rw [h8] at h5
          rw [← h6] at h
          exact h.elim (lineAux_pos (hM List.mem_cons_self) 2 (by norm_num)) h5
        have h8 : ¬ (Nat.mul 4 x.1 ≤ 4 * j ∧ 4 * j - Nat.mul 4 x.1 = 0) := by
          change ¬ (4 * x.1 ≤ 4 * j ∧ 4 * j - 4 * x.1 = 0); omega
        have h9 : (decide (Nat.mul 4 x.1 ≤ 4 * j) && decide (4 * j - Nat.mul 4 x.1 = 0)) = false := by
          rw [← Bool.decide_and]; exact decide_eq_false h8
        rw [h9]; rfl
      · exact h1
  exact key L fun _ h => h

/-- The other way round: what `sh` does to a set. -/
theorem fill_bit {w : ℕ} {E : Dir} {sh : ℕ → ℕ} (hE : E ∈ dirs)
    (hsh : ∀ F c c', F.testBit (4 * c') = true → c' + E.2 = c + E.1 → (sh F).testBit (4 * c) = true) {t : ℕ} (ht : t < 1024) :
    ∀ n m F j, m ≤ n → j < 1024 → F.testBit (4 * j) = true → Way (occ w) E t j m →
      (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun _ ih F => fc (sh F) fun G => fc (Nat.land G (Nat.xor (occ w) O1)) fun H =>
        Nat.lor G (bi (Nat.beq H 0) 0 (ih H))) n F).testBit (4 * t) = true := by
  intro n
  induction n with
  | zero => intro m F j h1 _ _ h3; have := h3.1; omega
  | succ n ih =>
    intro m F j h1 hj h2 h3
    change (Nat.lor (sh F) (bi (Nat.beq (Nat.land (sh F) (Nat.xor (occ w) O1)) 0) 0 _)).testBit (4 * t) = true
    rw [t_or, Bool.or_eq_true]
    obtain ⟨g1, g2, g3, g4⟩ := h3
    obtain ⟨c, rfl⟩ : ∃ c, m = c + 1 := ⟨m - 1, by omega⟩
    rcases Nat.eq_zero_or_pos c with rfl | h5
    · left; exact hsh F t j h2 (by simpa using g3)
    · right
      have h6 : ∃ c', c' < 1024 ∧ c' + c * E.2 = t + c * E.1 ∧ j + E.2 = c' + E.1 := by
        refine ⟨j + E.2 - E.1, ?_⟩
        simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hE
        rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at g3 ⊢ <;> omega
      obtain ⟨c', h7, h8, h9⟩ := h6
      have h10 := g4 c c' h5 (by omega) h8
      have h11 : (Nat.land (sh F) (Nat.xor (occ w) O1)).testBit (4 * c') = true := by
        rw [t_and, hsh F c' j h2 h9, t_xor, h10, t_O1, decide_eq_true h7]; rfl
      have h12 : Nat.land (sh F) (Nat.xor (occ w) O1) ≠ 0 := by
        intro h12; rw [h12] at h11; simp at h11
      rw [beq_eq, decide_eq_false h12]
      exact ih c _ c' (by omega) h7 h11 ⟨h5, by omega, h8, fun l d h13 h14 h15 => g4 l d h13 (by omega) h15⟩

theorem fill_shr {w d t j m F : ℕ} (hE : (d, 0) ∈ dirs) (ht : t < 1024) (hj : j < 1024) (hF : F.testBit (4 * j) = true)
    (h : Way (occ w) (d, 0) t j m) {n : ℕ} (hn : n = 4 * d) :
    (fill (Nat.xor (occ w) O1) (fun F => Nat.shiftRight F n) F).testBit (4 * t) = true := by
  subst hn
  refine fill_bit (sh := fun F => Nat.shiftRight F (4 * d)) hE (fun F c c' h1 h2 => ?_) ht 32 m F j (by have := h.2.1; omega) hj hF h
  rw [t_shr, ← h1]; congr 1; simp only at h2; omega

theorem fill_shl {w d t j m F : ℕ} (hE : (0, d) ∈ dirs) (ht : t < 1024) (hj : j < 1024) (hF : F.testBit (4 * j) = true)
    (h : Way (occ w) (0, d) t j m) {n : ℕ} (hn : n = 4 * d) :
    (fill (Nat.xor (occ w) O1) (fun F => Nat.shiftLeft F n) F).testBit (4 * t) = true := by
  subst hn
  refine fill_bit (sh := fun F => Nat.shiftLeft F (4 * d)) hE (fun F c c' h1 h2 => ?_) ht 32 m F j (by have := h.2.1; omega) hj hF h
  simp only at h2
  rw [t_shl, show 4 * c - 4 * d = 4 * c' by omega, h1, Bool.and_true, decide_eq_true_eq]; omega

theorem far_bit {L : Lines} {w a t j m S : ℕ} {E : Dir} (hE : E ∈ dirs) (ht : t < 1024) (hj : j < 1024) (hS : S.testBit (4 * j) = true)
    (hl : lineOf L j E = 0 ∨ lineOf L j E = a) (h : Way (occ w) E t j m) : (farR (occ w) S a L).testBit (4 * t) = true := by
  have h0 : S ≠ 0 := by rintro rfl; simp at hS
  unfold farR
  rw [bi_eq, beq_eq, decide_eq_false h0]
  simp only [Bool.false_eq_true, ↓reduceIte, fc, t_or, Bool.or_eq_true]
  have h1 := own_bit hS hl
  have hE' := hE
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (Or.inl (Or.inl (fill_shr hE' ht hj h1 h rfl)))
  · exact Or.inl (Or.inl (Or.inr (fill_shl hE' ht hj h1 h rfl)))
  · exact Or.inl (Or.inr (Or.inl (fill_shr hE' ht hj h1 h rfl)))
  · exact Or.inl (Or.inr (Or.inr (fill_shl hE' ht hj h1 h rfl)))
  · exact Or.inr (Or.inl (Or.inl (fill_shr hE' ht hj hS h rfl)))
  · exact Or.inr (Or.inl (Or.inr (fill_shl hE' ht hj hS h rfl)))
  · exact Or.inr (Or.inr (Or.inl (fill_shr hE' ht hj hS h rfl)))
  · exact Or.inr (Or.inr (Or.inr (fill_shl hE' ht hj hS h rfl)))

theorem ble_eq (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := by rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_eq]

theorem q_bit {L : Lines} {w a t : ℕ} (hw : Full w) (ht : Inner 1 t) (ha : a ≠ 0) (h : comes L w t a = true) :
    (qR (occ w) w a L).testBit (4 * t) = true := by
  unfold qR
  rw [bi_eq, bi_eq, beq_eq, decide_eq_false ha, ble_eq]
  simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
  unfold comes at h
  split_ifs at h ⊢ with h1
  · rw [List.any_eq_true] at h
    obtain ⟨E, hE, h2⟩ := h
    rw [decide_eq_true_eq] at h2
    obtain ⟨m, h3, h4, -⟩ := walk_way hw hE ht
    rw [h2] at h3 h4
    rw [show Nat.mul 4 (Nat.sub a 100) = 4 * (a - 100) from rfl, t_allR]
    exact ⟨rev E, rev_mem hE, (ray_iff (rev_mem hE) h4).2 ⟨m, h3.rev hE⟩⟩
  · rw [List.any_eq_true] at h
    obtain ⟨E, hE, h2⟩ := h
    rw [decide_eq_true_eq] at h2
    obtain ⟨m, h3, h4, -⟩ := walk_way hw hE ht
    exact far_bit hE ht.lt h4 (by rw [t_eights]; exact decide_eq_true ⟨h4, h2.1⟩) h2.2 h3

/-! ### Lists of states -/

theorem bits_mem {f : ℕ → List St → List St} {G : ℕ → List St → Prop} (hG : ∀ l A B, A ⊆ B → G l A → G l B) {r : List St}
    (hf : ∀ l r, bad ∈ f l r ∨ (r ⊆ f l r ∧ G l (f l r))) (m : ℕ) :
    bad ∈ bits f m r ∨ (r ⊆ bits f m r ∧ ∀ q, m.testBit q = true → G q (bits f m r)) := by
  unfold bits
  generalize 200 = n
  induction n generalizing m with
  | zero => left; exact List.mem_singleton.2 rfl
  | succ n ih =>
    change bad ∈ bi (Nat.beq m 0) r (f (lg m) _) ∨ (r ⊆ bi (Nat.beq m 0) r (f (lg m) _) ∧ ∀ q, _ → G q (bi (Nat.beq m 0) r (f (lg m) _)))
    rw [bi_eq, beq_eq]
    split_ifs with h
    · right
      rw [decide_eq_true_eq] at h
      subst h
      exact ⟨List.Subset.refl _, fun q hq => by simp at hq⟩
    · generalize lg m = l
      rcases hf l (Nat.rec (motive := fun _ => ℕ → List St) (fun _ => [bad]) (fun _ ih m => bi (Nat.beq m 0) r (fc (lg m) fun l =>
        f l (ih (Nat.xor m (Nat.shiftLeft 1 l))))) n (Nat.xor m (Nat.shiftLeft 1 l))) with h1 | ⟨h1, h2⟩
      · exact Or.inl h1
      · rcases ih (Nat.xor m (Nat.shiftLeft 1 l)) with h3 | ⟨h3, h4⟩
        · exact Or.inl (h1 h3)
        · refine Or.inr ⟨fun x hx => h1 (h3 hx), fun q hq => ?_⟩
          by_cases h5 : q = l
          · rw [h5]; exact h2
          · refine hG _ _ _ h1 (h4 q ?_)
            rw [t_xor, hq, t_shl, t_one]
            have : ¬ (l ≤ q ∧ q - l = 0) := by omega
            rw [← Bool.decide_and, decide_eq_false this]; rfl

theorem bits_cons {g : ℕ → St} {r : List St} (m : ℕ) : bad ∈ bits (fun l r => List.cons (g l) r) m r ∨
    (r ⊆ bits (fun l r => List.cons (g l) r) m r ∧ ∀ q, m.testBit q = true → g q ∈ bits (fun l r => List.cons (g l) r) m r) :=
  bits_mem (G := fun l A => g l ∈ A) (fun _ _ _ h1 h2 => h1 h2)
    (fun _ _ => Or.inr ⟨fun _ hx => List.mem_cons_of_mem _ hx, List.mem_cons_self⟩) m

theorem pow_bit {x l q : ℕ} (h : Nat.beq x (Nat.shiftLeft 1 l) = true) (hq : x.testBit q = true) : l = q := by
  rw [beq_eq, decide_eq_true_eq] at h
  rw [h, t_shl, t_one, ← Bool.decide_and, decide_eq_true_eq] at hq
  omega

/-- One entry for each direction in which the first piece is white or the border. -/
theorem fst8_mem {oc hi i : ℕ} {f : ℕ → Dir → List St → List St} {G : ℕ → Dir → List St → Prop} (hG : ∀ l D A B, A ⊆ B → G l D A → G l D B)
    {r : List St} (hf : ∀ l D r, bad ∈ f l D r ∨ (r ⊆ f l D r ∧ G l D (f l D r))) :
    bad ∈ fst8 oc hi i f r ∨ (r ⊆ fst8 oc hi i f r ∧
      ∀ D ∈ dirs, ∀ q, (ray oc i D).testBit q = true → hi.testBit q = true → G q D (fst8 oc hi i f r)) := by
  unfold fst8
  simp only [fc]
  generalize dirs = M
  induction M with
  | nil => exact Or.inr ⟨List.Subset.refl _, fun D hD => by simp at hD⟩
  | cons D M ih =>
    simp only
    generalize (List.rec (motive := fun _ => List St) r (fun D _ ih => bi (Nat.beq (Nat.land (ray oc i D) hi) 0) ih
      (bi (Nat.beq (Nat.land (ray oc i D) hi) (Nat.shiftLeft 1 (lg (Nat.land (ray oc i D) hi)))) (f (lg (Nat.land (ray oc i D) hi)) D ih) [bad])) M) = R at ih ⊢
    rw [bi_eq, bi_eq]
    generalize lg (Nat.land (ray oc i D) hi) = l
    split_ifs with h1 h2
    · rcases ih with h3 | ⟨h3, h4⟩
      · exact Or.inl h3
      · refine Or.inr ⟨h3, fun E hE q h5 h6 => ?_⟩
        rcases List.mem_cons.1 hE with rfl | h7
        · exfalso
          rw [beq_eq, decide_eq_true_eq] at h1
          have := t_and (ray oc i E) hi q
          rw [h1, h5, h6] at this; simp at this
        · exact h4 E h7 q h5 h6
    · rcases hf l D R with h3 | ⟨h3, h4⟩
      · exact Or.inl h3
      · rcases ih with h5 | ⟨h5, h6⟩
        · exact Or.inl (h3 h5)
        · refine Or.inr ⟨List.Subset.trans h5 h3, fun E hE q h7 h8 => ?_⟩
          rcases List.mem_cons.1 hE with rfl | h9
          · have e : l = q := pow_bit h2 (by rw [t_and, h7, h8]; rfl)
            rw [← e]; exact h4
          · exact hG _ _ _ _ h3 (h6 E h9 q h7 h8)
    · exact Or.inl (List.mem_singleton.2 rfl)

end Rays
end InfiniteChess
