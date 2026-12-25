import conjectures.posa_square_cycle.Tab

namespace Posa

open Finset

/-- the five places `t, .., t+4` of a row as a number -/
def code (X : ℕ → ℕ) (t : ℕ) : ℕ :=
  X t + 2 * X (t + 1) + 4 * X (t + 2) + 8 * X (t + 3) + 16 * X (t + 4)

theorem code_bit {X : ℕ → ℕ} (h : ∀ t, X t ≤ 1) (t j : ℕ) :
    (code X t).testBit j = true → X (t + j) = 1 ∧ j ≤ 4 := by
  have h0 := h t
  have h1 := h (t + 1)
  have h2 := h (t + 2)
  have h3 := h (t + 3)
  have h4 := h (t + 4)
  intro hb
  have hlt : code X t < 32 := by unfold code; omega
  by_cases hj : j ≤ 4
  · refine ⟨?_, hj⟩
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hb
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    unfold code at hb
    rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num at hb ⊢ <;> omega
  · rw [Nat.testBit_lt_two_pow] at hb
    · exact absurd hb (by simp)
    · calc code X t < 2 ^ 5 := hlt
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- no path from `t` (first `A`, second `B`) to `t+2`, `t+3` (second last `C`, last `D`) -/
def NoP (A B C D : ℕ → ℕ) : Prop := ∀ t s, s = t + 2 ∨ s = t + 3 →
  A t = 1 → A (t + 1) = 1 → B (t + 1) = 1 → C s = 1 → D s = 1 → D (s + 1) = 1 → False

theorem no_mask {A B C D : ℕ → ℕ} (hA : ∀ t, A t ≤ 1) (hB : ∀ t, B t ≤ 1) (hC : ∀ t, C t ≤ 1)
    (hD : ∀ t, D t ≤ 1) (h : NoP A B C D) (t : ℕ) :
    ex (code A t) (code B t) &&& en (code C t) (code D t) = 0 := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.zero_testBit]
  by_contra hcon
  rw [Bool.not_eq_false] at hcon
  simp only [ex, en, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, Bool.and_eq_true,
    Bool.or_eq_true] at hcon
  obtain ⟨⟨⟨a1, a2⟩, a3⟩, h4⟩ := hcon
  have a1 := (code_bit hA t _ a1).1
  have a2 := (code_bit hA t _ a2).1
  have a3 := (code_bit hB t _ a3).1
  rcases h4 with ⟨⟨a4, a5⟩, a6⟩ | ⟨⟨a4, a5⟩, a6⟩
  · have a4 := (code_bit hC t _ a4).1
    have a5 := (code_bit hD t _ a5).1
    have a6 := (code_bit hD t _ a6).1
    refine h (t + i) (t + i + 2) (Or.inl rfl) a1 ?_ ?_ ?_ ?_ ?_
    · exact (congrArg A (by ring)).trans a2
    · exact (congrArg B (by ring)).trans a3
    · exact (congrArg C (by ring)).trans a4
    · exact (congrArg D (by ring)).trans a5
    · exact (congrArg D (by ring)).trans a6
  · have a4 := (code_bit hC t _ a4).1
    have a5 := (code_bit hD t _ a5).1
    have a6 := (code_bit hD t _ a6).1
    refine h (t + i) (t + i + 3) (Or.inr rfl) a1 ?_ ?_ ?_ ?_ ?_
    · exact (congrArg A (by ring)).trans a2
    · exact (congrArg B (by ring)).trans a3
    · exact (congrArg C (by ring)).trans a4
    · exact (congrArg D (by ring)).trans a5
    · exact (congrArg D (by ring)).trans a6

def okc (A B : Nat) : Bool := (A &&& 15 == 15) || ((A &&& 30 == 30) || ((B &&& 15 == 15) ||
  ((B &&& 30 == 30) || (!(ex A B &&& en A B == 0) || (!(ex B A &&& en B A == 0) || okp A B)))))

theorem okc_true : ((List.range 32).all fun A => (List.range 32).all fun B => okc A B) = true := by
  decide +kernel

/-- the allowed pairs of rows -/
theorem okp_true (A : ℕ) (hA : A < 32) (B : ℕ) (hB : B < 32) (h1 : A &&& 15 ≠ 15)
    (h2 : A &&& 30 ≠ 30) (h3 : B &&& 15 ≠ 15) (h4 : B &&& 30 ≠ 30) (h5 : ex A B &&& en A B = 0)
    (h6 : ex B A &&& en B A = 0) : okp A B = true := by
  have h := okc_true
  simp only [List.all_eq_true, List.mem_range] at h
  have h := h A hA B hB
  simpa [okc, h1, h2, h3, h4, h5, h6] using h

theorem code_lt {X : ℕ → ℕ} (h : ∀ t, X t ≤ 1) (t : ℕ) : code X t < 32 := by
  have h0 := h t
  have h1 := h (t + 1)
  have h2 := h (t + 2)
  have h3 := h (t + 3)
  have h4 := h (t + 4)
  unfold code; omega

theorem code_four {X : ℕ → ℕ} (h : ∀ t, X t ≤ 1)
    (h4 : ∀ t, X t + X (t + 1) + X (t + 2) + X (t + 3) ≤ 3) (t : ℕ) :
    code X t &&& 15 ≠ 15 ∧ code X t &&& 30 ≠ 30 := by
  constructor
  · intro he
    have b : ∀ j, j < 4 → X (t + j) = 1 := fun j hj => (code_bit h t j (by
      have : (code X t &&& 15).testBit j = true := by rw [he]; interval_cases j <;> decide
      rw [Nat.testBit_and, Bool.and_eq_true] at this; exact this.1)).1
    have := h4 t
    have b0 := b 0 (by omega)
    have b1 := b 1 (by omega)
    have b2 := b 2 (by omega)
    have b3 := b 3 (by omega)
    simp only [Nat.add_zero] at b0
    omega
  · intro he
    have b : ∀ j, 1 ≤ j → j < 5 → X (t + j) = 1 := fun j hj hj' => (code_bit h t j (by
      have : (code X t &&& 30).testBit j = true := by rw [he]; interval_cases j <;> decide
      rw [Nat.testBit_and, Bool.and_eq_true] at this; exact this.1)).1
    have := h4 (t + 1)
    have b1 := b 1 (by omega) (by omega)
    have b2 := b 2 (by omega) (by omega)
    have b3 := b 3 (by omega) (by omega)
    have b4 := b 4 (by omega) (by omega)
    simp only [add_assoc, Nat.reduceAdd] at this
    omega

/-- **Three rows.** If the three rows have at least `2c` ones in a period of `c` places, then every
window of five places belongs to one of the two periodic patterns. -/
theorem three_rows {X Y Z : ℕ → ℕ} {c : ℕ} (hc0 : 0 < c) (hX : ∀ t, X t ≤ 1) (hY : ∀ t, Y t ≤ 1)
    (hZ : ∀ t, Z t ≤ 1) (pX : ∀ t, X (t + c) = X t) (pY : ∀ t, Y (t + c) = Y t)
    (pZ : ∀ t, Z (t + c) = Z t)
    (fX : ∀ t, X t + X (t + 1) + X (t + 2) + X (t + 3) ≤ 3)
    (fY : ∀ t, Y t + Y (t + 1) + Y (t + 2) + Y (t + 3) ≤ 3)
    (fZ : ∀ t, Z t + Z (t + 1) + Z (t + 2) + Z (t + 3) ≤ 3)
    (xy : NoP X Y X Y) (yx : NoP Y X Y X) (xz : NoP X Z X Z) (zx : NoP Z X Z X) (yz : NoP Y Z Y Z)
    (zy : NoP Z Y Z Y) (xyz : NoP X Y Y Z) (xzy : NoP X Z Z Y) (yxz : NoP Y X X Z)
    (yzx : NoP Y Z Z X) (zxy : NoP Z X X Y) (zyx : NoP Z Y Y X)
    (hsum : 2 * c ≤ ∑ t ∈ range c, (X t + Y t + Z t)) (t : ℕ) :
    isF (code X t) (code Y t) (code Z t) = true := by
  have hgood : ∀ t, good (code X t) (code Y t) (code Z t) = true := by
    intro t
    have ho : ∀ {A B : ℕ → ℕ}, (∀ t, A t ≤ 1) → (∀ t, B t ≤ 1) →
        (∀ t, A t + A (t + 1) + A (t + 2) + A (t + 3) ≤ 3) →
        (∀ t, B t + B (t + 1) + B (t + 2) + B (t + 3) ≤ 3) → NoP A B A B → NoP B A B A →
        okp (code A t) (code B t) = true := by
      intro A B hA hB fA fB ab ba
      have a := code_four hA fA t
      have b := code_four hB fB t
      exact okp_true _ (code_lt hA t) _ (code_lt hB t) a.1 a.2 b.1 b.2 (no_mask hA hB hA hB ab t)
        (no_mask hB hA hB hA ba t)
    have h1 := chk_true
    simp only [chk, List.all_eq_true, List.mem_range] at h1
    have h2 := h1 _ (code_lt hX t) _ (code_lt hY t)
    rw [ho hX hY fX fY xy yx] at h2
    simp only [Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_range] at h2
    have h3 := h2 _ (code_lt hZ t)
    rw [ho hX hZ fX fZ xz zx, ho hY hZ fY fZ yz zy] at h3
    have h4 : tri3 (code X t) (code Y t) (code Z t) = true := by
      simp only [tri3, no_mask hX hY hY hZ xyz t, no_mask hX hZ hZ hY xzy t,
        no_mask hY hX hX hZ yxz t, no_mask hY hZ hZ hX yzx t, no_mask hZ hX hX hY zxy t,
        no_mask hZ hY hY hX zyx t]
      rfl
    rw [h4] at h3
    simpa using h3
  set Φ : ℕ → ℕ := fun t => pt (code X t % 16) (code Y t % 16) (code Z t % 16) with hΦ
  set nf : ℕ → ℕ := fun t => if isF (code X t) (code Y t) (code Z t) then 0 else 1 with hnf
  have hstep : ∀ t, Φ t + 12 * (X (t + 4) + Y (t + 4) + Z (t + 4)) + nf t ≤ Φ (t + 1) + 24 := by
    intro t
    have h1 := Nat.le_of_ble_eq_true (hgood t)
    have e : ∀ {A : ℕ → ℕ}, (∀ t, A t ≤ 1) → code A t / 16 = A (t + 4) ∧
        code A t / 2 = code A (t + 1) % 16 := by
      intro A hA
      have h0 := hA t
      have h1 := hA (t + 1)
      have h2 := hA (t + 2)
      have h3 := hA (t + 3)
      have h4 := hA (t + 4)
      have h5 := hA (t + 5)
      simp only [code, add_assoc, Nat.reduceAdd]
      omega
    rw [(e hX).1, (e hY).1, (e hZ).1, (e hX).2, (e hY).2, (e hZ).2] at h1
    exact h1
  have pc : ∀ {A : ℕ → ℕ}, (∀ t, A (t + c) = A t) → ∀ t, code A (t + c) = code A t := by
    intro A hA t
    simp only [code]
    rw [hA, show t + c + 1 = t + 1 + c by ring, hA, show t + c + 2 = t + 2 + c by ring, hA,
      show t + c + 3 = t + 3 + c by ring, hA, show t + c + 4 = t + 4 + c by ring, hA]
  have pΦ : ∀ t, Φ (t + c) = Φ t := fun t => by simp only [hΦ, pc pX, pc pY, pc pZ]
  have pnf : ∀ t, nf (t + c) = nf t := fun t => by simp only [hnf, pc pX, pc pY, pc pZ]
  have s1 := sum_le_sum (s := range c) fun t _ => hstep t
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, smul_eq_mul] at s1
  have s2 := sum_period pΦ 1
  have s3 := sum_period (c := c) (g := fun t => X t + Y t + Z t) (fun t => by simp only [pX, pY, pZ]) 4
  simp only [add_comm 1, add_comm 4, sum_add_distrib] at s2 s3
  simp only [sum_add_distrib] at hsum
  have s4 : ∑ t ∈ range c, nf t = 0 := by omega
  have hc : ∀ t, nf (t % c) = nf t := by
    intro t
    conv_rhs => rw [← Nat.mod_add_div t c]
    induction t / c with
    | zero => simp
    | succ m ih => rw [show t % c + c * (m + 1) = t % c + c * m + c by ring, pnf, ← ih]
  have := (sum_eq_zero_iff.1 s4) (t % c) (mem_range.2 (Nat.mod_lt _ hc0))
  rw [hc] at this
  simp only [hnf] at this
  by_contra hcon
  rw [ite_eq_right hcon] at this
  omega

end Posa
