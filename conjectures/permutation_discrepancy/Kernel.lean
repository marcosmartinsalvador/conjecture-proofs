import Mathlib

/-! Linear forms on `V = (ZMod 3)^m`: some class of a form always has a large sum. -/

namespace PermDisc

/-- The strings of length `m` over `ZMod 3`. -/
abbrev V (m : ℕ) := Fin m → ZMod 3

/-- The cyclic kernel: `1` one step ahead, `-1` one step behind. -/
def chi (t : ZMod 3) : ℤ := if t = 1 then 1 else if t = 2 then -1 else 0

lemma chi_zero : chi 0 = 0 := by decide

variable {m : ℕ}

def dot (a u : V m) : ZMod 3 := ∑ i, a i * u i

lemma dot_sub (a u v : V m) : dot a (u - v) = dot a u - dot a v := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]

lemma dot_zero (a : V m) : dot a 0 = 0 := by simp [dot]

def lev (w : V m) (t : ZMod 3) : ℤ := ∑ a : V m, if dot a w = t then 1 else 0

lemma lev_shift {w : V m} (hw : w ≠ 0) (t : ZMod 3) : lev w t = lev w 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  have hi' : w i * w i = 1 := by
    have : ∀ z : ZMod 3, z ≠ 0 → z * z = 1 := by decide
    exact this _ hi
  have key : ∀ a : V m, dot (a + Pi.single i (t * w i)) w = dot a w + t := by
    intro a
    have h1 : ∑ x, (Pi.single i (t * w i) : V m) x * w x = t := by
      rw [Finset.sum_eq_single i]
      · simp [mul_assoc, hi']
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · simp
    simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib, h1]
  unfold lev
  rw [← Equiv.sum_comp (Equiv.addRight (Pi.single i (t * w i) : V m))]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Equiv.coe_addRight, key]
  simp

lemma lev_sum (w : V m) : ∑ t : ZMod 3, lev w t = 3 ^ m := by
  unfold lev
  rw [Finset.sum_comm]
  simp [ZMod.card]

/-- The number of linear forms that vanish at `w`, times three. -/
lemma three_lev (w : V m) : 3 * lev w 0 = 3 ^ m + if w = 0 then 2 * 3 ^ m else 0 := by
  by_cases hw : w = 0
  · subst hw
    simp [lev, dot_zero, ZMod.card]; ring
  · have h := lev_sum w
    rw [Finset.sum_congr rfl fun t _ => lev_shift hw t] at h
    simp [ZMod.card] at h
    simp [hw, h]

lemma odd_sq {z : ℤ} (h : Odd z) : 1 ≤ z ^ 2 := by
  obtain ⟨k, rfl⟩ := h
  nlinarith [show 0 ≤ k * (k + 1) by rcases le_or_gt 0 k with h | h <;> nlinarith]

/-- The sum of `X` over the class `dot a z = e`. -/
def cls (X : V m → ℤ) (j : V m × ZMod 3) : ℤ := ∑ z, if dot j.1 z = j.2 then X z else 0

lemma cls_sq (X : V m → ℤ) : 3 * ∑ j, cls X j ^ 2 = 3 ^ m * (2 * ∑ z, X z ^ 2 + (∑ z, X z) ^ 2) := by
  have h1 : ∑ j, cls X j ^ 2 = ∑ z, ∑ z', X z * X z' * lev (z - z') 0 := by
    have h2 : ∀ j : V m × ZMod 3, cls X j ^ 2 =
        ∑ z, ∑ z', X z * X z' * (if dot j.1 z = j.2 then (if dot j.1 z' = j.2 then 1 else 0) else 0) := by
      intro j
      unfold cls
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
      split_ifs <;> simp
    simp only [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z' _ => ?_
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    congr 1
    unfold lev
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, dot_sub, sub_eq_zero]
    simp only [eq_comm]
  have h3 : ∀ z, 3 * ∑ z', X z * X z' * lev (z - z') 0 = 3 ^ m * (2 * X z ^ 2 + X z * ∑ z', X z') := by
    intro z
    have h4 : ∀ z', 3 * (X z * X z' * lev (z - z') 0) =
        3 ^ m * X z * X z' + if z = z' then 2 * 3 ^ m * (X z * X z') else 0 := by
      intro z'
      calc _ = X z * X z' * (3 * lev (z - z') 0) := by ring
        _ = _ := by rw [three_lev]; simp only [sub_eq_zero]; split_ifs <;> ring
    rw [Finset.mul_sum, Finset.sum_congr rfl fun z' _ => h4 z', Finset.sum_add_distrib, Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_univ _), ← Finset.mul_sum]
    ring
  rw [h1, Finset.mul_sum, Finset.sum_congr rfl fun z _ => h3 z, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  ring

/-- For odd `X` the class sums have a mean square of at least a constant times `3 ^ m`. -/
lemma cls_large (X : V m → ℤ) (hX : ∀ z, Odd (X z)) : 2 * (3 ^ m * 3 ^ m) ≤ 3 * ∑ j, cls X j ^ 2 := by
  have h1 : (3 : ℤ) ^ m ≤ ∑ z, X z ^ 2 := by
    calc (3 : ℤ) ^ m = ∑ _z : V m, (1 : ℤ) := by simp [ZMod.card]
      _ ≤ _ := Finset.sum_le_sum fun z _ => odd_sq (hX z)
  have h2 : (0 : ℤ) < 3 ^ m := by positivity
  rw [cls_sq]
  nlinarith [mul_le_mul_of_nonneg_left h1 h2.le, mul_nonneg h2.le (sq_nonneg (∑ z, X z))]

end PermDisc
