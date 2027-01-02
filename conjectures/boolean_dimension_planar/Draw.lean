import conjectures.boolean_dimension_planar.PMap

/-!
From a drawing with straight edges, no two vertices above one another, to a plane map `PMap`.
-/

namespace BDP

open Classical

/-- the sign of the difference of two lines over the common part of two intervals -/
theorem strip {xa xb xv xc p q : ℝ} (hab : xa < xb) (hvc : xv < xc)
    (N : ∀ x, xa ≤ x → x ≤ xb → xv ≤ x → x ≤ xc → p + q * x = 0 →
      (x = xa ∨ x = xb) ∧ (x = xv ∨ x = xc))
    (h1 : xa = xv → p + q * xa = 0) (h2 : xb = xc → p + q * xb = 0) (hne : ¬ (xa = xv ∧ xb = xc))
    (hl : max xa xv < min xb xc) :
    ((xa < xv ∧ p + q * xv < 0) ∨ (xa = xv ∧ q ≤ 0) ∨ (xv < xa ∧ p + q * xa < 0)) ↔
    ((xc < xb ∧ p + q * xc < 0) ∨ (xb = xc ∧ 0 ≤ q) ∨ (xb < xc ∧ p + q * xb < 0)) := by
  have hl1 := lt_of_le_of_lt (le_max_left _ _) hl
  have hl2 := lt_of_le_of_lt (le_max_right _ _) hl
  have hl3 := lt_of_lt_of_le hl1 (min_le_right _ _)
  have hl4 := lt_of_lt_of_le hl2 (min_le_left _ _)
  clear hl hl1 hl2
  -- no zero strictly between `l` and `r`
  have Z : ∀ l r, l < r → xa ≤ l → xv ≤ l → r ≤ xb → r ≤ xc → (xa = l ∨ xv = l) →
      (xb = r ∨ xc = r) → (p + q * l < 0 → 0 < p + q * r → False) ∧
        (0 < p + q * l → p + q * r < 0 → False) := by
    intro l r hlr a1 a2 a3 a4 a5 a6
    have key : p + q * l ≠ 0 → p + q * r ≠ 0 → (p + q * l) * (p + q * r) < 0 → False := by
      intro b1 b2 b3
      have hq : q ≠ 0 := by rintro rfl; nlinarith [mul_self_nonneg p]
      have e : p + q * (-p / q) = 0 := by field_simp; ring
      have e1 : ∀ x, p + q * x = q * (x - (-p / q)) := by intro x; field_simp; ring
      rw [e1, e1] at b3
      have b4 : (l - (-p / q)) * (r - (-p / q)) < 0 := by
        have : 0 < q * q := mul_self_pos.2 hq
        by_contra h
        nlinarith [mul_nonneg this.le (not_lt.1 h)]
      have b5 : l < -p / q ∧ -p / q < r := by
        constructor
        · by_contra h; nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 h)) (sub_nonneg.2 (le_trans (not_lt.1 h) hlr.le))]
        · by_contra h; nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 h)) (sub_nonneg.2 (le_trans hlr.le (not_lt.1 h)))]
      obtain ⟨c1, c2⟩ := N _ (a1.trans b5.1.le) (b5.2.le.trans a3) (a2.trans b5.1.le)
        (b5.2.le.trans a4) e
      rcases c1 with c | c
      · linarith [b5.1]
      · linarith [b5.2]
    exact ⟨fun b1 b2 => key b1.ne b2.ne' (mul_neg_of_neg_of_pos b1 b2),
      fun b1 b2 => key b1.ne' b2.ne (mul_neg_of_pos_of_neg b1 b2)⟩
  -- a zero at an end is a common end
  have W1 : xa < xv → p + q * xv ≠ 0 := fun h e => by
    rcases (N xv h.le hl4.le le_rfl hvc.le e).1 with c | c <;> linarith
  have W2 : xv < xa → p + q * xa ≠ 0 := fun h e => by
    rcases (N xa le_rfl hab.le h.le hl3.le e).2 with c | c <;> linarith
  have W3 : xc < xb → p + q * xc ≠ 0 := fun h e => by
    rcases (N xc hl3.le h.le hvc.le le_rfl e).1 with c | c <;> linarith
  have W4 : xb < xc → p + q * xb ≠ 0 := fun h e => by
    rcases (N xb hab.le le_rfl hl4.le h.le e).2 with c | c <;> linarith
  rcases lt_trichotomy xa xv with a | a | a <;> rcases lt_trichotomy xb xc with b | b | b
  · have z := Z xv xb hl4 a.le le_rfl le_rfl b.le (Or.inr rfl) (Or.inl rfl)
    simp only [a, a.ne, a.not_gt, b, b.ne, b.not_gt, true_and, false_and, or_false, false_or]
    have := W1 a; have := W4 b
    constructor <;> intro h <;> by_contra h' <;> rcases lt_or_gt_of_ne ‹p + q * xv ≠ 0› with c | c <;>
      rcases lt_or_gt_of_ne ‹p + q * xb ≠ 0› with d | d <;> first | exact z.1 c d | exact z.2 c d | linarith
  · have e := h2 b
    have w := W1 a
    subst b
    simp only [a, a.ne, a.not_gt, lt_irrefl, true_and, false_and, or_false, false_or]
    have t : p + q * xv = q * (xv - xb) := by linarith
    rw [t]
    constructor
    · intro h; by_contra h'; nlinarith
    · intro h
      rcases h.lt_or_eq with h | h
      · nlinarith
      · exact absurd (by rw [t, ← h, zero_mul]) w
  · have z := Z xv xc hvc a.le le_rfl b.le le_rfl (Or.inr rfl) (Or.inr rfl)
    simp only [a, a.ne, a.not_gt, b, b.ne', b.not_gt, true_and, false_and, or_false, false_or]
    have := W1 a; have := W3 b
    constructor <;> intro h <;> by_contra h' <;> rcases lt_or_gt_of_ne ‹p + q * xv ≠ 0› with c | c <;>
      rcases lt_or_gt_of_ne ‹p + q * xc ≠ 0› with d | d <;> first | exact z.1 c d | exact z.2 c d | linarith
  · have e := h1 a
    have w := W4 b
    subst a
    simp only [b, b.ne, b.not_gt, lt_irrefl, true_and, false_and, or_false, false_or]
    have t : p + q * xb = q * (xb - xa) := by linarith
    rw [t]
    constructor
    · intro h
      rcases h.lt_or_eq with h | h
      · nlinarith
      · exact absurd (by rw [t, h, zero_mul]) w
    · intro h; by_contra h'; nlinarith
  · exact absurd ⟨a, b⟩ hne
  · have e := h1 a
    have w := W3 b
    subst a
    simp only [b, b.ne', b.not_gt, lt_irrefl, true_and, false_and, or_false, false_or]
    have t : p + q * xc = q * (xc - xa) := by linarith
    rw [t]
    constructor
    · intro h
      rcases h.lt_or_eq with h | h
      · nlinarith
      · exact absurd (by rw [t, h, zero_mul]) w
    · intro h; by_contra h'; nlinarith
  · have z := Z xa xb hab le_rfl a.le le_rfl b.le (Or.inl rfl) (Or.inl rfl)
    simp only [a, a.ne', a.not_gt, b, b.ne, b.not_gt, true_and, false_and, or_false, false_or]
    have := W2 a; have := W4 b
    constructor <;> intro h <;> by_contra h' <;> rcases lt_or_gt_of_ne ‹p + q * xa ≠ 0› with c | c <;>
      rcases lt_or_gt_of_ne ‹p + q * xb ≠ 0› with d | d <;> first | exact z.1 c d | exact z.2 c d | linarith
  · have e := h2 b
    have w := W2 a
    subst b
    simp only [a, a.ne', a.not_gt, lt_irrefl, true_and, false_and, or_false, false_or]
    have t : p + q * xa = q * (xa - xb) := by linarith
    rw [t]
    constructor
    · intro h; by_contra h'; nlinarith
    · intro h
      rcases h.lt_or_eq with h | h
      · nlinarith
      · exact absurd (by rw [t, ← h, zero_mul]) w
  · have z := Z xa xc hl3 le_rfl a.le b.le le_rfl (Or.inl rfl) (Or.inr rfl)
    simp only [a, a.ne', a.not_gt, b, b.ne', b.not_gt, true_and, false_and, or_false, false_or]
    have := W2 a; have := W3 b
    constructor <;> intro h <;> by_contra h' <;> rcases lt_or_gt_of_ne ‹p + q * xa ≠ 0› with c | c <;>
      rcases lt_or_gt_of_ne ‹p + q * xc ≠ 0› with d | d <;> first | exact z.1 c d | exact z.2 c d | linarith

end BDP
